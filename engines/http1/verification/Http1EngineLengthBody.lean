import Http1EngineLengthBody.Frame
import Http1EngineLengthBody.Basics
import Http1EngineLengthBody.Octets
import Http1EngineLengthBody.Reading
import Http1EngineLengthBody.Commands
import Http1EngineLengthBody.OwnWork
import Http1EngineLengthBody.ReceiveServer
import Http1EngineLengthBody.ReceiveClient
import Http1EngineLengthBody.Assembly
import Http1EngineLengthBody.Steps
import Http1EngineLengthBody.Entry

/-! # The HTTP/1 engine's steps, for the length-body rule

The modules under `Http1EngineLengthBody/` describe each translated call of
the engine as the reading of RFC 9112 6.3 item 6 needs it (`Frame`, `Basics`,
`Octets`, `Reading`, `Commands`, `OwnWork`, `ReceiveServer`,
`ReceiveClient`, `Assembly`), one theorem per kind of atomic step (`Steps`),
and the entry calls as atomic steps (`Entry`). `Http1EngineLengthBodyRun`
puts them together over a run; `Http1EngineLengthBodyRfc` states the
theorem. -/
