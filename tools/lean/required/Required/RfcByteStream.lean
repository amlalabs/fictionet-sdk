import RestsOnFoundations
import ByteStream.Satisfiable

/-! The release theorems of the library `rfcByteStream`: each rests on Lean's
foundations alone (`RestsOnFoundations`). -/

#rests_on_foundations
  ByteStream.Satisfiable.RingBuffer.obligations
  ByteStream.Satisfiable.RingBuffer.cryptoObligations
