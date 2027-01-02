import TcpLayer.Inv.TopInv.SynLeads
import TcpLayer.Lemmas.Queue.SynPasses
import TcpLayer.Lemmas.Sack.SkipsReported

/-! # What the log shows of a segment that a connection sends

It carries no text that the peer reported (`SkipsKept`), and as a SYN it leaves with no reset of an ABORT owed for its pair
(`SynLeads`), since no connection has the pair of a row that owes a reset (`PairsFree`). In the queue it passes only what was put
off (`SynPasses`). -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpLayerTopInv
open TcpLayerTopHandshakeOpen (abort_owner)

set_option autoImplicit false

namespace TcpLayerTopRowsInvPlus

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : TcpHostConfig} {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey} {deviceMtu : U32}
  {s : Tcp M Bf Rn Rw Ow} {log es : List (CallsEv Msg)}

/-- No connection is between the two sockets of a reset that a row owes. -/
def PairsFree (mem : memory.Memory M Bf Rn Rw Ow) (s : Tcp M Bf Rn Rw Ow) : Prop :=
  ∀ ⦃i j row owing ends⦄, SlotSome mem s i row → HasFourTuple row.state → SlotSome mem s j owing →
    TcpEffect.resetEnds owing.reset = some ends → row.ends ≠ ends

/-- What the events `es` of a step from `s` after `log` show of a segment that a connection sends. -/
structure SegmentKept (mem : memory.Memory M Bf Rn Rw Ow) (s : Tcp M Bf Rn Rw Ow) (config : TcpHostConfig)
    (key : Std.Array U8 32#usize) (cookieKey : Option TcpCookieKey) (deviceMtu : U32) (log es : List (CallsEv Msg)) : Prop where
  skips : SkipsKept config key cookieKey deviceMtu log es
  syns : PairsFree mem s → EachAt (fun done => SynLeads (log ++ done)) es
  passes : PairWaits mem s → OpeningWaits mem s log → EachAt (fun done => SynPasses (WaitsBefore mem s) (log ++ done)) es

/-- A SYN of a connection in the table leaves with no reset of an ABORT owed for its pair. -/
theorem PairsFree.synLeads (free : PairsFree mem s) (queue : HostQueueInv mem laws s log) {i : Usize} {row : conn.Conn Bf Rn}
    (slot : SlotSome mem s i row) (four : HasFourTuple row.state) {pair : Lookup.Pair Address}
    (goes : endsToPair row.ends = pair) {nm : Nat} {opens : Option Opens} {tx : Tx} {more : SendMore} :
    SynLeads log (.host (.conn nm ⟨some pair, opens, .entry (.sent tx more)⟩)) := fun _ => by
  obtain ⟨owed, state, -⟩ := queue.owed_match
  refine ⟨pair, owed, rfl, state, fun reset inside its => ?_⟩
  obtain ⟨j, owing, held, -, owes⟩ := abort_owner queue.owed_match state inside (its.trans goes.symm)
  exact free slot four held owes rfl

end TcpLayerTopRowsInvPlus
