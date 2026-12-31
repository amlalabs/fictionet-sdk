import TcpLayer.Lemmas.Close.Spec.AbortAtSpec
import TcpLayer.Top.Calls.RowOver
import TcpLayer.Top.Join.ResolutionHost

/-! # An ABORT of a row in LISTEN

It has no other end to tell, so it queues no reset (RFC 9293 3.10.5), and the row owed none. So nothing is left of it. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopJoin TcpLayerStepClock

set_option autoImplicit false

namespace TcpTop

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : TcpHostConfig} {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey} {deviceMtu : U32}
  {before after : Tcp M Bf Rn Rw Ow} {l : List TcpSettleEv} {h : List LayerEvSettle} {at_ : Usize} {row : conn.Conn Bf Rn}

theorem abort_at_listen (rel : TcpRel mem laws config key cookieKey deviceMtu before l h) (slot : SlotSome mem before at_ row)
    (listens : row.incarnation.state = .Listen) (owned : row.orphaned = false) {now : U64} {said : Option Bool}
    (run : stream.Tcp.abort_at mem before now at_ = ok (said, after)) :
    (∃ row, SlotSome mem after at_ row ∧ RowOver row) ∧ after.owed_len = before.owed_len ∧
      after.generation = before.generation := by
  obtain ⟨_, _, base, -⟩ := rel
  obtain ⟨_, -, rows, -⟩ := base.witness
  have open_ : row.incarnation.state ≠ .Closed := by rw [listens]; exact nofun
  obtain ⟨count, counted, inside, read⟩ := id slot
  obtain ⟨_, _, seen, lent⟩ := laws.rows.1 before.rows at_
  cases Library.ok_inj (read.symm.trans seen)
  have same : (stepped before now).rows = before.rows := by rw [stepped_eq]
  have call := TcpEffect.abort_at_seated mem before now at_ (same ▸ lent) fun closed => absurd closed open_
  rw [run, bind_ok, uncurry_apply_pair, TcpEffect.Tcp.host_call_eq, step_clock_eq, bind_ok, uncurry_apply_pair] at call
  obtain ⟨_, _, _, abort, _, again, -, -, held⟩ := TcpLayerTopCloseSpec.host_abort_spec mem laws.rows (stepped before now)
    (effNow before now) ⟨at_, row.generation⟩
  obtain ⟨-, rfl⟩ := Library.ok_pair_inj (call.symm.trans abort)
  cases Library.ok_inj ((same ▸ again).symm.trans read)
  obtain ⟨_, _, aborted, ⟨sameCount, wrote⟩, -⟩ :=
    (held row rfl ⟨rfl, owned⟩).2 (by simp [TcpLayerTopCloseSpec.isTimeWaitDue, conn.Conn.state, listens])
  obtain ⟨_, _, ran, -, taken⟩ := TcpLayerTopCloseSpec.abort_spec _ _ _ _ _
  cases Library.ok_inj (aborted.symm.trans ran)
  obtain ⟨rfl, -, -, reset⟩ := taken open_
  refine ⟨⟨_, ⟨count, sameCount.trans (same ▸ counted), inside, (wrote at_).trans (ite_eq_left rfl)⟩,
    (TcpEffect.abort_closed aborted).1, (reset ?_).trans (rows.rows.live_no_reset at_ row slot open_)⟩, by rw [stepped_eq], by rw [stepped_eq]⟩
  simp [TcpLayerTopCloseSpec.AbortSends, conn.Conn.state, listens]

end TcpTop
