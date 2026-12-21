# Local subset of Palomar's source metadata checks. Editorial relevance
# and the accuracy of the cited relationships still require review.
module PalomarSources
  TYPES = ["paper", "book", "web discussion", "folklore", "original-proof", "other"].freeze
  SUBSTANTIVE = %w[formalizes adapts independently-proves].freeze
  RELATIONSHIPS = (SUBSTANTIVE + %w[background other]).freeze

  def self.origin(sources)
    unless sources.is_a?(Array) && !sources.empty?
      raise ArgumentError, "sources must be a nonempty list"
    end

    original = substantive = false
    sources.each_with_index do |source, i|
      path = "sources[#{i}]"
      raise ArgumentError, "#{path} must be a mapping" unless source.is_a?(Hash)
      title = source["title"]
      unless title.is_a?(String) && !title.strip.empty?
        raise ArgumentError, "#{path}.title must be a nonempty string"
      end
      if source.key?("type") && !TYPES.include?(source["type"])
        raise ArgumentError, "#{path}.type is invalid (#{source['type'].inspect})"
      end
      rel = source["relationship"]
      raise ArgumentError, "#{path}.relationship is invalid" unless RELATIONSHIPS.include?(rel)
      if source["type"] == "original-proof"
        raise ArgumentError, "#{path} requires relationship other" unless rel == "other"
        original = true
      end
      substantive ||= SUBSTANTIVE.include?(rel)
    end
    raise ArgumentError, "original-proof conflicts with source-based work" if original && substantive
    raise ArgumentError, "sources lack a result origin" unless original || substantive

    original ? "original" : "source-based"
  end
end
