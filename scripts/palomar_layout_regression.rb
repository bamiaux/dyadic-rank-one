require_relative "palomar_layout_preflight"
require "tmpdir"

module PalomarLayoutRegression
  include PalomarLayoutPreflight

  def self.assert_equal(expected, actual, label)
    raise "#{label}: expected #{expected.inspect}, got #{actual.inspect}" unless expected == actual
  end

  def self.entry(path, content: nil, size: nil, regular: true, symlink: false)
    PalomarLayoutPreflight::Entry.new(
      path: path,
      content: content,
      size: size || content&.bytesize || 0,
      regular: regular,
      symlink: symlink
    )
  end

  def self.valid_lean(lines)
    "module\n" + "-- line\n" * (lines - 1)
  end

  def self.run
    assert_equal(0, PalomarLayoutPreflight.physical_line_count(""), "empty line count")
    assert_equal(1, PalomarLayoutPreflight.physical_line_count("a\n"), "terminated line count")
    assert_equal(1, PalomarLayoutPreflight.physical_line_count("a"), "unterminated line count")
    assert_equal(2, PalomarLayoutPreflight.physical_line_count("a\r\nb\r\n"), "CRLF line count")
    assert_equal(2, PalomarLayoutPreflight.physical_line_count("a\n\n"), "blank trailing line count")

    commented = "-- leading comment\r\n/- outer /- nested -/ comment -/\n module\r\n"
    assert_equal(true, PalomarLayoutPreflight.module_header?(commented), "commented module header")
    assert_equal(false, PalomarLayoutPreflight.module_header?("/-! module docs -/\nmodule\n"), "module documentation before header")
    assert_equal(false, PalomarLayoutPreflight.module_header?("/-- declaration docs -/\nmodule\n"), "declaration documentation before header")
    assert_equal(false, PalomarLayoutPreflight.module_header?("/- unterminated\nmodule\n"), "unterminated block comment")
    assert_equal(false, PalomarLayoutPreflight.module_header?("import Mathlib\nmodule\n"), "late module header")

    exact_lean = PalomarLayoutPreflight.validate([
      entry("Challenge.lean", content: "module\n"),
      entry("File.lean", content: valid_lean(10_000))
    ])
    assert_equal([], exact_lean.errors, "10,000 Lean lines")
    over_lean = PalomarLayoutPreflight.validate([
      entry("Challenge.lean", content: "module\n"),
      entry("File.lean", content: valid_lean(10_001))
    ])
    assert_equal(true, over_lean.errors.any? { |error| error.include?("10001 physical lines") }, "10,001 Lean lines")

    lakefile = PalomarLayoutPreflight.validate([
      entry("Challenge.lean", content: "module\n"),
      entry("lakefile.lean", content: "import Lake\n" + "-- line\n" * 9_999)
    ])
    assert_equal([], lakefile.errors, "lakefile header exception")
    lakefile_over = PalomarLayoutPreflight.validate([
      entry("Challenge.lean", content: "module\n"),
      entry("lakefile.lean", content: "import Lake\n" + "-- line\n" * 10_000)
    ])
    assert_equal(true, lakefile_over.errors.any? { |error| error.include?("exceeds 10000") }, "lakefile line limit")

    challenge_lines = PalomarLayoutPreflight.validate([entry("Challenge.lean", content: valid_lean(1_000))])
    assert_equal([], challenge_lines.errors, "1,000 Challenge lines")
    challenge_lines_over = PalomarLayoutPreflight.validate([entry("Challenge.lean", content: valid_lean(1_001))])
    assert_equal(true, challenge_lines_over.errors.any? { |error| error.include?("1001 physical lines") }, "1,001 Challenge lines")

    challenge_warning_boundary = PalomarLayoutPreflight.validate([entry("Challenge.lean", content: valid_lean(300))])
    assert_equal(false, challenge_warning_boundary.warnings.any? { |warning| warning.include?("physical lines") }, "300-line Challenge warning boundary")
    challenge_warning = PalomarLayoutPreflight.validate([entry("Challenge.lean", content: valid_lean(301))])
    assert_equal(true, challenge_warning.warnings.any? { |warning| warning.include?("physical lines") }, "301-line Challenge warning")

    challenge_bytes = "module " + "x" * (PalomarLayoutPreflight::MAX_CHALLENGE_BYTES - 7)
    exact_bytes = PalomarLayoutPreflight.validate([entry("Challenge.lean", content: challenge_bytes)])
    assert_equal([], exact_bytes.errors, "100 KiB Challenge")
    challenge_bytes_over = "module " + "x" * (PalomarLayoutPreflight::MAX_CHALLENGE_BYTES - 6)
    over_bytes = PalomarLayoutPreflight.validate([entry("Challenge.lean", content: challenge_bytes_over)])
    assert_equal(true, over_bytes.errors.any? { |error| error.include?("bytes exceeds") }, "100 KiB plus one byte")

    challenge_warning_bytes = "module " + "x" * (PalomarLayoutPreflight::WARN_CHALLENGE_BYTES - 7)
    exact_warning_bytes = PalomarLayoutPreflight.validate([entry("Challenge.lean", content: challenge_warning_bytes)])
    assert_equal(false, exact_warning_bytes.warnings.any? { |warning| warning.include?("bytes exceeds warning") }, "32 KiB Challenge warning boundary")
    over_warning_bytes = "module " + "x" * (PalomarLayoutPreflight::WARN_CHALLENGE_BYTES - 6)
    warning_bytes = PalomarLayoutPreflight.validate([entry("Challenge.lean", content: over_warning_bytes)])
    assert_equal(true, warning_bytes.warnings.any? { |warning| warning.include?("bytes exceeds warning") }, "32 KiB plus one byte warning")

    challenge_size = "module\n".bytesize
    exact_repo = PalomarLayoutPreflight.validate([
      entry("Challenge.lean", content: "module\n"),
      entry(".lake/Build.olean", size: PalomarLayoutPreflight::MAX_REPOSITORY_BYTES - challenge_size)
    ])
    assert_equal([], exact_repo.errors, "500 MiB checkout")
    assert_equal(PalomarLayoutPreflight::MAX_REPOSITORY_BYTES, exact_repo.metrics[:regular_file_bytes], "tracked .lake bytes count toward checkout size")
    over_repo = PalomarLayoutPreflight.validate([
      entry("Challenge.lean", content: "module\n"),
      entry(".lake/Build.olean", size: PalomarLayoutPreflight::MAX_REPOSITORY_BYTES - challenge_size + 1)
    ])
    assert_equal(true, over_repo.errors.any? { |error| error.include?("500 MiB") }, "500 MiB plus one byte")

    exclusions = PalomarLayoutPreflight.validate([
      entry("Challenge.lean", content: "module\n"),
      entry(".git/ignored.lean", content: "x\n" * 10_001, size: 900_000_000),
      entry(".lake/Generated.lean", content: "x\n" * 10_001, size: 50),
      entry("ignored.bin", size: 900_000_000, symlink: true, regular: false),
      entry("Linked.lean", size: 10, symlink: true, regular: false)
    ])
    assert_equal(true, exclusions.errors.any? { |error| error.include?("Linked.lean") && error.include?("symlinks") }, "Lean symlink rejection")
    assert_equal(false, exclusions.errors.any? { |error| error.include?(".git") || error.include?(".lake") || error.include?("900000000") }, "excluded paths and symlink size")
    assert_equal(57, exclusions.metrics[:regular_file_bytes], ".lake regular bytes counted, .git and symlink contents excluded")

    Dir.mktmpdir("palomar-layout-") do |root|
      raise "temporary Git repository init failed" unless system("git", "-C", root, "init", "--quiet")
      File.write(File.join(root, "Challenge.lean"), "module\n")
      File.write(File.join(root, "Tracked.lean"), "module\n")
      File.write(File.join(root, "Untracked.lean"), "import Mathlib\n")
      File.symlink("Tracked.lean", File.join(root, "Linked.lean"))
      Dir.mkdir(File.join(root, ".lake"))
      File.write(File.join(root, ".lake", "Build.olean"), "artifact\n")
      File.write(File.join(root, ".lake", "Generated.lean"), "import X\n")
      raise "temporary Git stage failed" unless system("git", "-C", root, "add", "Challenge.lean", "Tracked.lean", "Linked.lean")
      raise "temporary Git stage failed" unless system("git", "-C", root, "add", "--force", ".lake/Build.olean", ".lake/Generated.lean")

      snapshot = PalomarLayoutPreflight.snapshot(root)
      snapshot_result = PalomarLayoutPreflight.validate(snapshot)
      assert_equal(3, snapshot_result.metrics[:tracked_lean_sources], "tracked source snapshot")
      assert_equal(5, snapshot_result.metrics[:tracked_paths], "tracked .lake paths")
      assert_equal(32, snapshot_result.metrics[:regular_file_bytes], "tracked regular .lake bytes are counted")
      assert_equal(true, snapshot_result.errors.any? { |error| error.include?("Linked.lean") && error.include?("symlinks") }, "tracked Lean symlink")
      assert_equal(false, snapshot_result.errors.any? { |error| error.include?("Untracked.lean") }, "untracked source exclusion")
    end

    puts "Palomar layout boundary regressions passed."
  end
end

PalomarLayoutRegression.run
