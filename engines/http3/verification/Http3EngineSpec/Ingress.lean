import Http3EngineSpec

/-!
The engine is shared by all streams. A live parser cursor is separate from
that engine; every byte call receives the current engine and returns its actual
successor. Keeping a connection snapshot in each runtime cursor loses changes
made by other streams between fragments (RFC 9114 sections 4.1 and 6;
RFC 9204 sections 2.2.1 and 4.5.1.1).
-/

namespace Http3Engine.Interface.Ingress

structure Start (σ δ : Type) where
  engine : σ
  cursor : δ

structure Read (σ δ : Type) where
  engine : σ
  cursor : δ
  rest : Bytes
  delivered : Option Event := none

end Http3Engine.Interface.Ingress
