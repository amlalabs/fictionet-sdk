import RestsOnFoundations
import Charsets.Iso2022ReadWork
import Charsets.NormalizeWork

/-! The release theorems of the library `rfcCharsets`: each rests on Lean's
foundations alone (`RestsOnFoundations`). -/

#rests_on_foundations
  Charsets.Iso2022.ReadWork.reads_work_bound
  Charsets.NormalizationWork.work_bound
