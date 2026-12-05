import Http1Engine.Lemmas.LengthBody.Frame
import Http1Engine.Lemmas.LengthBody.Basics
import Http1Engine.Lemmas.LengthBody.Octets
import Http1Engine.Lemmas.LengthBody.Reading
import Http1Engine.Lemmas.LengthBody.Commands
import Http1Engine.Lemmas.LengthBody.OwnWork
import Http1Engine.Lemmas.LengthBody.ReceiveServer
import Http1Engine.Lemmas.LengthBody.ReceiveClient
import Http1Engine.Lemmas.LengthBody.Assembly
import Http1Engine.Lemmas.LengthBody.Steps
import Http1Engine.Lemmas.LengthBody.Entry

/-! # The HTTP/1 engine's steps, for the length-body rule

The modules under `Http1EngineLengthBody/` describe each translated call of
the engine as the reading of RFC 9112 6.3 item 6 needs it (`Frame`, `Basics`,
`Octets`, `Reading`, `Commands`, `OwnWork`, `ReceiveServer`,
`ReceiveClient`, `Assembly`), one theorem per kind of atomic step (`Steps`),
and the entry calls as atomic steps (`Entry`). `Http1EngineLengthBodyRun`
puts them together over a run; `Http1EngineLengthBodyRfc` states the
theorem. -/
