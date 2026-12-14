import Http1Reference.ChunkedFacts2
import Http1Reference.ChunkedFacts3
import Http1Reference.ChunkedFacts4
import Http1Reference.ChunkedFacts5
import Http1Reference.ChunkedFacts6
import Http1Reference.ChunkedFacts7
import Http1Reference.ChunkedFacts
import Http1Reference.Chunked
import Http1Reference.ChunkExt
import Http1Reference.ChunkLine
import Http1Reference.Client
import Http1Reference.ClientOk2
import Http1Reference.ClientOk3
import Http1Reference.ClientOk4
import Http1Reference.ClientOk5
import Http1Reference.ClientOk
import Http1Reference.Coding
import Http1Reference.Config
import Http1Reference.ContentRange
import Http1Reference.Date
import Http1Reference.Expect
import Http1Reference.FieldSection
import Http1Reference.FieldValue
import Http1Reference.Framing
import Http1Reference.Head
import Http1Reference.Ip
import Http1Reference.Ip.Theorems2
import Http1Reference.KnownFields
import Http1Reference.Lang
import Http1Reference.ListSyntax
import Http1Reference.SendCheck
import Http1Reference.SendRules
import Http1Reference.ServerFacts
import Http1Reference.Server
import Http1Reference.Server.Theorems
import Http1Reference.ServerOk2
import Http1Reference.ServerOk3b
import Http1Reference.ServerOk3
import Http1Reference.ServerOk4b
import Http1Reference.ServerOk4
import Http1Reference.SpEqCodingFacts
import Http1Reference.SpEqCoding
import Http1Reference.SpEqFields
import Http1Reference.SpEq
import Http1Reference.SpEqLength
import Http1Reference.StatusLine
import Http1Reference.Target
import Http1Reference.Target.Theorems
import Http1Reference.Te
import Http1Reference.Token
import Http1Reference.Uri
import Http1Reference.Version

/-!
# Decision functions for the rules of `Http1ProtoSpec`

Functions over octets and fields that decide the grammar and the rules of
`Http1ProtoSpec`, each tied to the predicate it decides by an `_iff` or
soundness theorem, and the facts about the rules the properties of
`Http1Properties` rest on.
-/
