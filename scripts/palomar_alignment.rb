module PalomarAlignment
  def self.module_paths(value)
    value.split(/\s+\/\s+/, -1)
  end

  def self.declares?(path, qualified_name)
    return false unless File.file?(path)

    name = qualified_name.split(".").last
    declaration = /^[ \t]*(?:(?:private|protected|noncomputable|unsafe|partial)\s+)*(?:theorem|lemma|def|abbrev|opaque|inductive|structure|class)\s+#{Regexp.escape(name)}\b/
    File.read(path).match?(declaration)
  end
end
