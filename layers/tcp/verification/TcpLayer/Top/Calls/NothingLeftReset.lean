import TcpLayer.Lemmas.NothingLeft.PutOff
import TcpLayer.Top.Calls.Relation

/-! # Once the host has no segment left, the first reset it owes waits for the layer below

RFC 9293 3.10.7.1 and 3.5.2: the resets the host owes leave in order. After a `prepare` with no segment
the first of them, a reply or the reset of an ABORT, is one the layer below put off. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopJoin

set_option autoImplicit false

namespace TcpTop

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : memory.Config} {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey}
  {deviceMtu : U32} {s s' : Tcp M Bf Rn Rw Ow} {l es : List TcpSettleEv} {h h' : List LayerEvSettle}

/-- The first reset still owed is put off: `DEFERRED_OWED` is the mark of that reset alone. -/
theorem nothing_left_reset (rel : TcpRel mem laws config key cookieKey deviceMtu s l h) {now : U64}
    (none_ : (tcpTakes mem).LayerInst.prepare s now = ok (none, s'))
    (rel' : TcpRel mem laws config key cookieKey deviceMtu s' (l ++ es) h') {st : OwedState}
    (state : owedState (project (l ++ es)) = some st) {q : QueuedReply} {rest : List QueuedReply}
    (first : st.replies ++ st.aborts.map Prod.snd = q :: rest) :
    Tcp.waits_below mem s' = ok true ∧ (s'.deferred_mask &&& DEFERRED_OWED) ≠ 0#u8 := by
  obtain ⟨-, _, inv, -⟩ := rel
  obtain ⟨-, _, inv', -⟩ := rel'
  have put := TcpLayerNothingLeft.first_reset_put_off inv.toRel none_ inv'.toRel state first
  exact ⟨TcpLayerLetGo.waits_of_mask fun zero => put (by rw [zero]; simp), put⟩

end TcpTop
