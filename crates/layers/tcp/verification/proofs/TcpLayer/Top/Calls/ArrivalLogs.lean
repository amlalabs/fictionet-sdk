import TcpLayer.Lemmas.Sack.SkipsReported
import TcpLayer.Top.Calls.HandshakesKnown
import TcpLayer.Top.Calls.OnceOpened
import TcpLayer.Top.Calls.QuietCall

/-! # What an arrival adds to the log

`unopened_of_arrival`: it opens no connection that was there before with its SYN. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopRowsInvPlus TcpLayerTopJoin TcpLayerNoHangs TcpRowKept

set_option autoImplicit false

namespace TcpTop

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem} {config : TcpHostConfig}
  {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey} {deviceMtu : U32} {s s' : Tcp M Bf Rn Rw Ow}
  {l es : List (CallsEv Msg)} {h : List LayerEv} {ev : LayerEv} {b : Bl} {now : Nat} {i : Usize} {old row : conn.Conn Bf Rn}

/-- What an arrival adds to a record is one segment or error at most, and what the host sends for it waits. -/
theorem quietCall_of_arrival (before : TcpTopInvPlus mem laws config key cookieKey deviceMtu s l h)
    (after : TcpTopInvPlus mem laws config key cookieKey deviceMtu s' (l ++ es) (h ++ [ev]))
    (shape : ev = .below b ∨ ev = .offered b)
    (at_ : (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).At now es) (nm : Nat) :
    QuietCall now (subLog nm (toHostLog es)) := by
  obtain ⟨_, reads, -⟩ := after.witness
  refine quietCall_of_inv after (List.flatMap_eq_nil_iff.mp (nothing_down before after
    (by rcases shape with rfl | rfl <;> simp [downs]))) ?_ fun e member => .inr (at_ e member)
  refine (heard_le_took fun x inside => named_of_heard reads
    (by rw [toHostLog_append]; exact List.mem_append_right _ (mem_of_mem_subLog inside))).trans (List.countP_le_length.trans ?_)
  rw [show es.flatMap CallsEv.below = _ from (before.kept.step after.kept).1]
  rcases shape with rfl | rfl <;> simp [tookBelow]

/-- **A connection that was there before the arrival, with its SYN, is not opened by it.** -/
theorem unopened_of_arrival (known : HandshakesKnown mem s l)
    (before : TcpTopInvPlus mem laws config key cookieKey deviceMtu s l h)
    (after : TcpTopInvPlus mem laws config key cookieKey deviceMtu s' (l ++ es) (h ++ [ev]))
    (shape : ev = .below b ∨ ev = .offered b)
    (at_ : (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).At now es)
    (prior : SlotSome mem s i old) (slot : SlotSome mem s' i row) (same : row.generation = old.generation)
    (four₀ : HasFourTuple old.state) (four : HasFourTuple row.state)
    (begins : ¬ row.incarnation.send.iss.val < row.incarnation.send.una.val) (stays : Stays default row old) :
    ∀ e ∈ es, opens (slotRecordId i row) e = false := by
  obtain ⟨_, -, rows, -⟩ := after.witness
  refine unopened_of_stays before after prior slot same four₀ four
    (UScalar.eq_of_val_eq ((not_lt.mp begins).antisymm ((rows.1.slot_wf i row slot).connected four).iss_le_una)) stays
    (quietCall_of_arrival before after shape at_ _) ?_ (known.heeds prior)
  rw [show es.flatMap CallsEv.above = _ from (before.kept.step after.kept).2.1]
  rcases shape with rfl | rfl <;> simp [tookAbove]

end TcpTop
