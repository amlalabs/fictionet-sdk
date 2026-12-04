import RestsOnFoundations
import CodecChecksumSimd

/-! The release theorems of the library `codecChecksumSimd`: each rests on Lean's
foundations alone (`RestsOnFoundations`). -/

#rests_on_foundations
  CodecMeaning.ChecksumSimd.internet_simd_spec
  CodecMeaning.ChecksumSimd.work_partition
