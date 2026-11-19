module

public import QpackDecodeSpec.Table
public import QpackDecodeSpec.State
public import QpackDecodeSpec.Streams

/-! # QPACK decoding state (RFC 9204 sections 2 to 5)

The dynamic table and its positional view (`QpackDecodeSpec.Table`), the
encoder and decoder states, the instruction streams, field section
decoding with Required Insert Count, Base and blocked streams
(`QpackDecodeSpec.State`), and the encoder and decoder stream rules
(`QpackDecodeSpec.Streams`). Moved here from the HTTP/3 engine spec, names
and statements unchanged; the engine's `Http3EngineSpec.QpackTable`,
`Http3EngineSpec.QpackState` and `Http3EngineSpec.QpackStreams` now only
import these. -/
