import Charsets.Data.NormalizationTest.Group1
import Charsets.Data.NormalizationTest.Group2
import Charsets.Data.NormalizationTest.Group3
import Charsets.Data.NormalizationTest.Group4
import Charsets.Data.NormalizationTest.Group5
import Charsets.Data.NormalizationTest.Group6
import Charsets.Data.NormalizationTest.Group7

import Charsets.Table

/-!
# Normalization conformance test of Unicode 3.2.0

Columns c1 (source) and c4 (its Normalization Form KC) of every line of the
test file, in file order, in groups of 128 lines.

Generated file; do not edit. Generator: `Gen.lean` in this package, run as
`lake exe charsetsgen <source directory>`. Sources, as published:

* `NormalizationTest-3.2.0.txt`
  https://www.unicode.org/Public/3.2-Update/NormalizationTest-3.2.0.txt
  SHA-256 c4513869bb7098d19838be4a1fd5d760843c5804bfe03bd6bbb20623ceb6e57d
-/

namespace Charsets.Data

/-- Every test line, in file order. -/
def normalizationTests : List (List (List Nat × List Nat)) :=
  [normalizationTests0, normalizationTests1, normalizationTests2, normalizationTests3,
   normalizationTests4, normalizationTests5, normalizationTests6, normalizationTests7,
   normalizationTests8, normalizationTests9, normalizationTests10, normalizationTests11,
   normalizationTests12, normalizationTests13, normalizationTests14, normalizationTests15,
   normalizationTests16, normalizationTests17, normalizationTests18, normalizationTests19,
   normalizationTests20, normalizationTests21, normalizationTests22, normalizationTests23,
   normalizationTests24, normalizationTests25, normalizationTests26, normalizationTests27,
   normalizationTests28, normalizationTests29, normalizationTests30, normalizationTests31,
   normalizationTests32, normalizationTests33, normalizationTests34, normalizationTests35,
   normalizationTests36, normalizationTests37, normalizationTests38, normalizationTests39,
   normalizationTests40, normalizationTests41, normalizationTests42, normalizationTests43,
   normalizationTests44, normalizationTests45, normalizationTests46, normalizationTests47,
   normalizationTests48, normalizationTests49, normalizationTests50, normalizationTests51,
   normalizationTests52, normalizationTests53, normalizationTests54, normalizationTests55,
   normalizationTests56, normalizationTests57, normalizationTests58, normalizationTests59,
   normalizationTests60, normalizationTests61, normalizationTests62, normalizationTests63,
   normalizationTests64, normalizationTests65, normalizationTests66, normalizationTests67,
   normalizationTests68, normalizationTests69, normalizationTests70, normalizationTests71,
   normalizationTests72, normalizationTests73, normalizationTests74, normalizationTests75,
   normalizationTests76, normalizationTests77, normalizationTests78, normalizationTests79,
   normalizationTests80, normalizationTests81, normalizationTests82, normalizationTests83,
   normalizationTests84, normalizationTests85, normalizationTests86, normalizationTests87,
   normalizationTests88, normalizationTests89, normalizationTests90, normalizationTests91,
   normalizationTests92, normalizationTests93, normalizationTests94, normalizationTests95,
   normalizationTests96, normalizationTests97, normalizationTests98, normalizationTests99,
   normalizationTests100, normalizationTests101, normalizationTests102, normalizationTests103,
   normalizationTests104, normalizationTests105, normalizationTests106, normalizationTests107,
   normalizationTests108, normalizationTests109, normalizationTests110, normalizationTests111,
   normalizationTests112, normalizationTests113, normalizationTests114, normalizationTests115,
   normalizationTests116, normalizationTests117, normalizationTests118, normalizationTests119,
   normalizationTests120, normalizationTests121, normalizationTests122, normalizationTests123,
   normalizationTests124, normalizationTests125, normalizationTests126, normalizationTests127,
   normalizationTests128, normalizationTests129, normalizationTests130, normalizationTests131,
   normalizationTests132]

end Charsets.Data
