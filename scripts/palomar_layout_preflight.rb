#!/usr/bin/env ruby

require "open3"

module PalomarLayoutPreflight
  MAX_LEAN_LINES = 10_000
  MAX_CHALLENGE_LINES = 1_000
  MAX_CHALLENGE_BYTES = 100 * 1024
  WARN_CHALLENGE_LINES = 300
  WARN_CHALLENGE_BYTES = 32 * 1024
  MAX_REPOSITORY_BYTES = 500 * 1024 * 1024

  Entry = Struct.new(:path, :size, :regular, :symlink, :content, keyword_init: true)
  Result = Struct.new(:errors, :warnings, :metrics, keyword_init: true)

  def self.physical_line_count(content)
    bytes = content.b
    return 0 if bytes.empty?

    bytes.count("\n") + (bytes.getbyte(-1) == 10 ? 0 : 1)
  end

  def self.module_header?(content)
    bytes = content.b
    index = 0

    loop do
      index += 1 while index < bytes.bytesize && whitespace?(bytes.getbyte(index))

      if bytes.byteslice(index, 2) == "--"
        newline = bytes.index("\n", index + 2)
        return false unless newline
        index = newline + 1
      elsif bytes.byteslice(index, 2) == "/-"
        return false if ["/-!", "/--"].include?(bytes.byteslice(index, 3))
        index = skip_block_comment(bytes, index)
        return false unless index
      else
        return bytes.byteslice(index, 6) == "module" &&
          (index + 6 == bytes.bytesize || whitespace?(bytes.getbyte(index + 6)))
      end
    end
  end

  def self.validate(entries)
    errors = []
    warnings = []
    source_entries = entries.reject { |entry| excluded_source_path?(entry.path) }
    lean_entries = source_entries.select { |entry| entry.path.end_with?(".lean") }

    lean_entries.each do |entry|
      if entry.symlink
        errors << "#{entry.path}: Lean symlinks are not allowed"
        next
      end
      unless entry.regular && entry.content
        errors << "#{entry.path}: tracked Lean source is missing or not a regular file"
        next
      end

      lines = physical_line_count(entry.content)
      if entry.path != "lakefile.lean" && !module_header?(entry.content)
        errors << "#{entry.path}: missing leading `module` header"
      end
      if lines > MAX_LEAN_LINES
        errors << "#{entry.path}: #{lines} physical lines exceeds #{MAX_LEAN_LINES}"
      end
    end

    challenge = source_entries.find { |entry| entry.path == "Challenge.lean" }
    if challenge.nil? || challenge.symlink || !challenge.regular || challenge.content.nil?
      errors << "Challenge.lean: tracked regular source is required"
    else
      lines = physical_line_count(challenge.content)
      bytes = challenge.size
      errors << "Challenge.lean: #{lines} physical lines exceeds #{MAX_CHALLENGE_LINES}" if lines > MAX_CHALLENGE_LINES
      errors << "Challenge.lean: #{bytes} bytes exceeds #{MAX_CHALLENGE_BYTES}" if bytes > MAX_CHALLENGE_BYTES
      warnings << "Challenge.lean: #{lines} physical lines exceeds warning threshold #{WARN_CHALLENGE_LINES}" if lines > WARN_CHALLENGE_LINES
      warnings << "Challenge.lean: #{bytes} bytes exceeds warning threshold #{WARN_CHALLENGE_BYTES}" if bytes > WARN_CHALLENGE_BYTES
    end

    repository_bytes = entries.reject { |entry| excluded_repository_path?(entry.path) }
      .select { |entry| entry.regular && !entry.symlink }.sum(&:size)
    if repository_bytes > MAX_REPOSITORY_BYTES
      errors << "tracked checkout: #{repository_bytes} regular-file bytes exceeds 500 MiB (#{MAX_REPOSITORY_BYTES})"
    end

    Result.new(
      errors: errors.sort,
      warnings: warnings.sort,
      metrics: {
        tracked_paths: entries.length,
        tracked_lean_sources: lean_entries.length,
        regular_file_bytes: repository_bytes,
        challenge_lines: challenge && challenge.content ? physical_line_count(challenge.content) : nil,
        challenge_bytes: challenge && challenge.content ? challenge.size : nil
      }
    )
  end

  def self.snapshot(root)
    stdout, stderr, status = Open3.capture3("git", "-C", root, "ls-files", "-z")
    raise "git ls-files failed: #{stderr}" unless status.success?

    stdout.split("\0").map do |path|
      full_path = File.join(root, path)
      begin
        stat = File.lstat(full_path)
      rescue Errno::ENOENT
        next Entry.new(path: path, size: 0, regular: false, symlink: false, content: nil)
      end

      symlink = stat.symlink?
      regular = stat.file?
      size = regular ? stat.size : 0
      content = if regular && path.end_with?(".lean")
        File.binread(full_path)
      end
      Entry.new(path: path, size: size, regular: regular, symlink: symlink, content: content)
    end.compact
  end

  def self.whitespace?(byte)
    [9, 10, 11, 12, 13, 32].include?(byte)
  end
  private_class_method :whitespace?

  def self.skip_block_comment(bytes, index)
    depth = 1
    index += 2
    while index < bytes.bytesize
      if bytes.byteslice(index, 2) == "/-"
        depth += 1
        index += 2
      elsif bytes.byteslice(index, 2) == "-/"
        depth -= 1
        index += 2
        return index if depth.zero?
      else
        index += 1
      end
    end
    nil
  end
  private_class_method :skip_block_comment

  def self.excluded_source_path?(path)
    path.split("/").any? { |component| component == ".git" || component == ".lake" }
  end
  private_class_method :excluded_source_path?

  def self.excluded_repository_path?(path)
    path.split("/").any? { |component| component == ".git" }
  end
  private_class_method :excluded_repository_path?

  def self.print_result(result)
    metrics = result.metrics
    puts "Palomar source-layout preflight: #{metrics[:tracked_lean_sources]} tracked Lean files; #{metrics[:tracked_paths]} tracked paths; #{metrics[:regular_file_bytes]} regular-file bytes"
    if metrics[:challenge_lines]
      puts "Challenge.lean: #{metrics[:challenge_lines]} physical lines, #{metrics[:challenge_bytes]} bytes"
    end
    result.warnings.each { |warning| warn "warning: #{warning}" }
    result.errors.each { |error| warn "error: #{error}" }
    result.errors.empty?
  end
end

if $PROGRAM_NAME == __FILE__
  root = File.expand_path("..", __dir__)
  result = PalomarLayoutPreflight.validate(PalomarLayoutPreflight.snapshot(root))
  exit(PalomarLayoutPreflight.print_result(result) ? 0 : 1)
end
