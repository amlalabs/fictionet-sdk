import TcpLayer.Lemmas.Wake.IdleOffer
import TcpLayer.Top.Calls.PreparedSteps
import TcpLayer.Top.Wake.IdleUntil
import TcpLayer.Top.Wake.ReachedRow

/-! # An idle host has nothing to send

`IdleUntil.prepare`: before its wake, an idle host that is asked for a segment has none, and stays idle past the clock of
the call. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostCalls TcpLayerTopInv TcpLayerTopJoin

set_option autoImplicit false

namespace TcpTop

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : TcpHostConfig} {key : Std.Array U8 32#usize}
  {cookieKey : Option TcpCookieKey} {deviceMtu : U32}
  {s next : Tcp M Bf Rn Rw Ow} {log : List TcpSettleEv} {h : List LayerEvSettle} {wake : U64} {t : Nat}

/-- A host at rest that puts nothing off has nothing to do until a later time. -/
theorem RestsAt.idle (rests : RestsAt mem s t) (rel : TcpRel mem laws config key cookieKey deviceMtu s log h)
    (free : s.deferred_mask = 0#u8) : ∃ wake : U64, t < wake.val ∧ IdleUntil mem s wake := by
  have far := rests.far
  have := seq.FAR_val
  refine ⟨U64.ofNat (t + 1) (by scalar_tac), by simp, rel.idle_until (TcpEffect.owed_none_of_free free rests.owed) free
    fun i row slot => ?_⟩
  obtain ⟨owes, later⟩ := rests.rows i row slot
  refine ⟨owes.resolve_right fun ⟨_, some_, _⟩ => some_ (by simp [free]), ?_⟩
  simpa using later fun off => by simp [free, TcpLayerTopTimersWakeStep.isDefRow] at off

/-- An idle host has no segment, and is idle past the clock of the call. -/
theorem IdleUntil.prepare (idle : IdleUntil mem s wake) (rel : TcpRel mem laws config key cookieKey deviceMtu s log h)
    {now : U64} {offer} (run : (tcpTakes mem).LayerInst.prepare s now = ok (offer, next))
    (early : max s.clock.val (callTime now) < wake.val) :
    offer = none ∧ ∃ later : U64, max s.clock.val (callTime now) < later.val ∧ IdleUntil mem next later := by
  obtain ⟨_, _, base⟩ := id rel
  obtain ⟨count, counted⟩ := idle.counted
  have chooses {o} (chosen : Tcp.choose_len mem s now = ok (o, next)) :=
    TcpLayerNoHangs.choose_len_idle mem laws counted idle.owed idle.mask (fun j row inside read =>
      have slot : SlotSome mem s j row := ⟨count, counted, inside, read⟩
      have ⟨owes, _, later⟩ := idle.rows j row slot
      { cold := fun _ _ hot => nomatch owes.symm.trans hot.1
        plan := fun some_ => nomatch owes.symm.trans some_
        later := early.trans_le later
        sound := row_sound base.1.toRel slot }) chosen
  have ran := (TcpEffect.Tcp.prepare_effect mem s now _ _).mp run
  obtain ⟨_, chosen⟩ := ran.chosen_len
  obtain ⟨rfl, free⟩ := chooses chosen
  obtain rfl : offer = none := by
    cases offer with
    | none => rfl
    | some => cases (chooses ran.offered).1
  obtain ⟨_, after, -⟩ := rel.prepare_steps run
  exact ⟨rfl, (prepare_none_rests rel run).idle after free⟩

#print axioms IdleUntil.prepare

end TcpTop
