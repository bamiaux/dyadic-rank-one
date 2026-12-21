require_relative "palomar_sources"
require_relative "palomar_alignment"

discussion = { "title" => "Specification", "type" => "web discussion", "relationship" => "formalizes" }
original = { "title" => "Result", "type" => "original-proof", "relationship" => "other" }
context = { "title" => "Survey", "type" => "paper", "relationship" => "background" }
additional = { "title" => "Related note", "relationship" => "other" }

raise unless PalomarSources.origin([discussion, context]) == "source-based"
raise unless PalomarSources.origin([original, context]) == "original"
raise unless PalomarSources.origin([original, context, additional]) == "original"
%w[adapts independently-proves].each do |rel|
  raise unless PalomarSources.origin([{ "title" => "Prior work", "relationship" => rel }]) == "source-based"
end

invalid = [
  nil, [], [nil], [context], [original, discussion], [discussion, original],
  [additional],
  [original.merge("relationship" => "background")],
  [discussion.merge("type" => "invalid-type")],
  [discussion.merge("type" => nil)],
  [discussion.merge("title" => " ")],
  [discussion, context.merge("relationship" => "cites")]
]
invalid.each do |sources|
  begin
    PalomarSources.origin(sources)
  rescue ArgumentError
    next
  end
  raise "Unexpectedly accepted #{sources.inspect}"
end
puts "Palomar source metadata regressions passed."

raise unless PalomarAlignment.module_paths("Challenge.lean / Solution.lean") ==
  ["Challenge.lean", "Solution.lean"]
raise unless PalomarAlignment.module_paths(" / ") == ["", ""]
raise unless PalomarAlignment.module_paths("Challenge.lean / ") == ["Challenge.lean", ""]
raise unless PalomarAlignment.module_paths(" / Solution.lean") == ["", "Solution.lean"]
raise unless PalomarAlignment.declares?("Solution.lean", "Dyadic.RankOne.constructiveRankOneDecision_spec")
raise unless PalomarAlignment.declares?("Dyadic/RankOne/QueryComplexity.lean",
  "Dyadic.RankOne.rankOneDecisionDepthOptimal")
raise if PalomarAlignment.declares?("Challenge.lean", "Dyadic.RankOne.notADeclaration")

puts "Palomar declaration alignment regressions passed."
