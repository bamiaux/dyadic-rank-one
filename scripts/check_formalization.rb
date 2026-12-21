require "json"
require "yaml"
require_relative "palomar_sources"
require_relative "palomar_alignment"

def ensure!(condition, message)
  abort "formalization check failed: #{message}" unless condition
end

metadata = YAML.safe_load_file("formalization.yaml", aliases: false)
ensure!(metadata.is_a?(Hash), "formalization.yaml must be a mapping")
ensure!(metadata["version"] == "v0.4", "metadata version must be v0.4")
schema_directive = File.open("formalization.yaml", &:readline)
ensure!(schema_directive.match?(%r{\A# yaml-language-server: \$schema=https://raw\.githubusercontent\.com/mathlib-initiative/formalization\.yaml/main/schema/formalization\.schema\.json\s*\z}),
  "formalization.yaml must retain the upstream schema editor directive")

project = metadata.fetch("project")
ensure!(project["license"] == "MIT", "project.license must be MIT")
ensure!(File.read("LICENSE").start_with?("MIT License\n"), "LICENSE must contain the MIT license text")
ensure!(!project.fetch("authors").empty?, "project.authors must be nonempty")
ensure!(!project.fetch("responsible_maintainers").empty?, "responsible_maintainers must be nonempty")

begin
  origin = PalomarSources.origin(metadata["sources"])
rescue ArgumentError => e
  abort "formalization check failed: #{e.message}"
end

allowed_axioms = %w[propext Classical.choice Quot.sound].sort
status = metadata.fetch("status")
ensure!(status["sorry_count"] == 0, "status.sorry_count must be zero for the certified development")
ensure!(status["sorry_in_definitions"] == 0, "status.sorry_in_definitions must be zero")
ensure!(status.fetch("axioms").sort == allowed_axioms, "status.axioms must match the approved axiom policy")

placeholders = lambda do |value|
  case value
  when Hash then value.any? { |key, child| placeholders.call(key) || placeholders.call(child) }
  when Array then value.any? { |child| placeholders.call(child) }
  when String then value.lstrip.match?(/\ATEMPLATE(?::|\z)/)
  else false
  end
end
ensure!(!placeholders.call(metadata), "metadata contains an unresolved TEMPLATE value")

solution = File.read("Solution.lean")
ensure!(!solution.match?(/\b(?:sorry|admit|native_decide)\b/), "Solution.lean contains a forbidden placeholder or tactic")

comparator = JSON.parse(File.read("comparator.json"))
ensure!(comparator["challenge_module"] == "Challenge", "Comparator must name Challenge")
ensure!(comparator["solution_module"] == "Solution", "Comparator must name Solution")
ensure!(comparator["permitted_axioms"].sort == allowed_axioms, "Comparator axioms must match the approved axiom policy")

alignment = metadata.fetch("alignment")
ensure!(alignment.is_a?(Hash) && alignment["namespace"] == "Dyadic.RankOne",
  "alignment namespace must be Dyadic.RankOne")
statements = alignment.fetch("statements")
ensure!(statements.is_a?(Array) && !statements.empty?, "alignment.statements must be a nonempty list")
by_name = {}
statements.each_with_index do |statement, i|
  path = "alignment.statements[#{i}]"
  ensure!(statement.is_a?(Hash), "#{path} must be a mapping")
  %w[source lean module status].each do |field|
    value = statement[field]
    ensure!(value.is_a?(String) && !value.strip.empty?, "#{path}.#{field} must be nonempty")
  end
  name = statement["lean"]
  ensure!(!by_name.key?(name), "alignment contains duplicate declaration #{name}")
  modules = PalomarAlignment.module_paths(statement["module"])
  ensure!(!modules.empty? && modules.all? { |module_name| File.file?(module_name) },
    "#{path}.module must identify existing source files")
  ensure!(modules.all? { |module_name| PalomarAlignment.declares?(module_name, name) },
    "#{path}.module must contain declaration #{name}")
  by_name[name] = statement
end

theorem_names = comparator.fetch("theorem_names")
definition_names = comparator.fetch("definition_names")
ensure!(theorem_names.is_a?(Array) && definition_names.is_a?(Array),
  "Comparator root lists must be arrays")
theorem_names.each do |name|
  entry = by_name[name]
  ensure!(entry, "alignment is missing Comparator theorem #{name}")
  ensure!(entry["status"] == "proved", "alignment must mark #{name} as proved")
  modules = PalomarAlignment.module_paths(entry.fetch("module"))
  ensure!(modules.any? { |module_name| module_name != "Challenge.lean" },
    "alignment must identify a proved source for Comparator theorem #{name}")
end
definition_names.each do |name|
  entry = by_name[name]
  ensure!(entry, "alignment is missing Comparator definition #{name}")
  ensure!(entry["status"] == "supplied", "alignment must mark #{name} as supplied")
  modules = PalomarAlignment.module_paths(entry.fetch("module"))
  ensure!(modules.any? { |module_name| module_name != "Challenge.lean" },
    "alignment must identify a Solution source for supplied definition #{name}")
end

challenge_imports = File.read("Challenge.lean").scan(/^(?:public )?import\s+(\S+)/).flatten
ensure!(challenge_imports.all? { |name| name.start_with?("Mathlib.") }, "Challenge may only import Mathlib modules")

puts "Local formalization checks passed (origin: #{origin})."
