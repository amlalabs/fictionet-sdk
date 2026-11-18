import QuicTrace.Relation

namespace QuicTrace
open QuicSpec

def padding : FrameView := ⟨.padding, 0, [0], [], []⟩

inductive Failure where
  | firstInitial (actualFirstOffset : Option Nat)
  | packetNumberReused
  | payload (index : Nat)
  | header (index : Nat)
  | frameRule (index frameIndex : Nat)
deriving DecidableEq, Repr

def failures (ps : List PacketView) : List Failure :=
  (if OpeningOk ps then [] else
    [.firstInitial ((ps.find? (fun p => !p.fromServer)).bind fun p =>
      (firstCrypto p.frameList).map Prod.fst)]) ++
  (if (ps.map PacketNumber).Nodup then [] else [.packetNumberReused]) ++
  (ps.zipIdx.flatMap fun (p, i) =>
    (if EncodedPayloadOk p then [] else [.payload i]) ++
    match p.packetType with
    | none => [.header i]
    | some t =>
      (if HeaderOk p t then [] else [.header i]) ++
      (p.frameList.zipIdx.filterMap fun (f, j) =>
        if FrameRules p t f then none else some (.frameRule i j)))

end QuicTrace
