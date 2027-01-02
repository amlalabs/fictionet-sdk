import TcpLayer.Top.Form.OwedAtOpening
import TcpLayer.Lemmas.RowsInvPlus.RecordsStepOfTuple
import TcpLayer.Top.Calls.HeardOnRecord
import TcpLayer.Top.Calls.LastOpening
import TcpLayer.Top.Calls.OpensOnce

/-! # A connection opens only in an arrival or in an active OPEN

The log has an event that opens a connection only where TCP took a segment from IP, or an active OPEN from its user. -/

open Machines.Calls TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpLayerTopInv TcpLayerTopRowsInvPlus
open TcpTop (FromPeer Heard heard_le_took mem_subLog_of_entry named_of_heard)

set_option autoImplicit false

namespace TcpLayerTopJoin

/-- TCP takes a record from IP, or an active OPEN. -/
def MayOpen : LayerEv → Prop
  | .below _ | .above (.call (.OpenActive .., _)) => True
  | _ => False

/-- The user asks for an active OPEN. -/
private def AsksOpen : Above → Prop
  | .opens _ (.openActive ..) | .call _ (.openActive ..) => True
  | _ => False

private theorem nothing_took {xs done : List LayerEv} (quiet : ∀ b, .below b ∉ xs) :
    ∀ b ∈ tookBelow tcpReading done xs, ¬ FromPeer b := by
  induction xs generalizing done with
  | nil => nofun
  | cons x xs ih =>
    refine fun b inside => (List.mem_append.mp inside).elim (fun here => ?_) (ih (fun b there => quiet b (.tail _ there)) b)
    cases x with
    | below => exact (quiet _ (.head _)).elim
    | unsent why =>
      cases List.mem_singleton.mp here
      cases why <;> exact id
    | waiting | failed => cases List.mem_singleton.mp here; exact id
    | _ => simp [tcpReading] at here

private theorem nothing_asked {xs done : List LayerEv} (quiet : ∀ x ∈ xs, ¬ MayOpen x) :
    ∀ a ∈ tookAbove tcpReading done xs, ¬ AsksOpen a := by
  induction xs generalizing done with
  | nil => nofun
  | cons x xs ih =>
    rw [List.forall_mem_cons] at quiet
    refine fun a inside => (List.mem_append.mp inside).elim (fun here => ?_) (ih quiet.2 a)
    cases x with
    | above w =>
      cases List.mem_singleton.mp here
      cases w with
      | unit rq | request rq => cases rq
      | refusal => exact id
      | call q =>
        obtain ⟨c, _⟩ := q
        cases c with
        | OpenActive => exact fun _ => quiet.1 trivial
        | Set _ setting =>
          show ¬ AsksOpen (.call _ (tcpSettingAsk setting))
          unfold tcpSettingAsk
          repeat' split
          all_goals exact id
        | _ => exact id
    | _ => simp [tcpReading] at here

variable {M Bf Rn Rw Ow : Type} {mem : fictionet_layer_tcp.memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : TcpHostConfig} {key : Aeneas.Std.Array Aeneas.Std.U8 32#usize} {cookieKey : Option TcpCookieKey}
  {deviceMtu : Aeneas.Std.U32} {s next : fictionet_layer_tcp.Tcp M Bf Rn Rw Ow} {log es : List (CallsEv Msg)} {h xs : List LayerEv}

/-- Where TCP takes nothing from IP, no record hears a segment, and none gets one rebuilt. -/
private theorem deaf (before : TcpTopInvPlus mem laws config key cookieKey deviceMtu s log h)
    (after : TcpTopInvPlus mem laws config key cookieKey deviceMtu next (log ++ es) (h ++ xs)) (quiet : ∀ b, .below b ∉ xs)
    {nm : Nat}
    {x} (there : x ∈ subLog nm (toHostLog es)) : ¬ Heard x.ev ∧ ∀ e, x.ev ≠ .rebuilt e := by
  obtain ⟨_, reads, -⟩ := after.witness
  have unheard {x} (there : x ∈ subLog nm (toHostLog es)) : ¬ Heard x.ev := fun heard => by
    have few := heard_le_took fun y inside => named_of_heard reads (nm := nm) (x := y)
      (toHostLog_append log es ▸ List.mem_append_right _ (TcpLayerCookie.conn_mem_of_mem_subLog inside))
    have none_ : (es.flatMap CallsEv.below).countP (FromPeer ·) = 0 := List.countP_eq_zero.mpr fun b inside => by
      simpa using nothing_took quiet b ((before.kept.step after.kept).1 ▸ inside)
    exact (List.countP_pos_iff.mpr ⟨x, there, decide_eq_true heard⟩).not_ge (few.trans none_.le)
  exact ⟨unheard there, TcpLayerCookie.no_rebuilt_of_quiet_suffix (toHostLog_append log es ▸ reads.2.cookieOpensOk)
    (fun _ there _ _ is => unheard there (by unfold Heard; rw [is]; trivial)) _ there⟩

/-- **A step that takes nothing from IP opens no connection that was there.** -/
theorem unopened_of_untaken (before : TcpTopInvPlus mem laws config key cookieKey deviceMtu s log h)
    (after : TcpTopInvPlus mem laws config key cookieKey deviceMtu next (log ++ es) (h ++ xs)) (quiet : ∀ b, .below b ∉ xs)
    {nm : Nat}
    (named : nm ∈ names (toHostLog log)) : ∀ e ∈ es, opens nm e = false := by
  obtain ⟨_, reads, rows, -⟩ := after.witness
  have code := TcpLayerLate.CodeRead.of_host after.only_logged after.opened reads rows.1
    (toHostLog_append log es ▸ TcpLayerTopFrameToListen.mem_names_append.mpr (.inl named))
  rw [toHostLog_append, TcpLayerTopRecoverable.subLog_append] at code
  exact TcpTop.unopened_of_record (TcpTop.unopened_of_unheard code (fun none_ => subLog_ne_nil _ named none_)
    (fun x there _ _ is => (deaf before after quiet there).1 (by rw [is]; trivial)) fun x there =>
        (deaf before after quiet there).2)

/-- **A step that takes neither a segment nor an active OPEN opens no connection.** -/
theorem nothing_opens (before : TcpTopInvPlus mem laws config key cookieKey deviceMtu s log h)
    (after : TcpTopInvPlus mem laws config key cookieKey deviceMtu next (log ++ es) (h ++ xs)) (quiet : ∀ x ∈ xs, ¬ MayOpen x) :
    ∀ e ∈ es, ∀ nm, opens nm e = false := by
  have silent b (inside : .below b ∈ xs) := quiet (.below b) inside trivial
  intro e inside nm
  by_contra opened
  have logged {id x} (is : e = .host (.conn id x)) : x ∈ subLog id (toHostLog es) := mem_subLog_of_entry (by
    obtain ⟨_, _, rfl⟩ := List.append_of_mem inside
    simp [toHostLog_append, is, toHostLog])
  unfold opens at opened
  split at opened
  · next id _ asked _ _ _ _ =>
    refine nothing_asked quiet _ ((before.kept.step after.kept).2.1 ▸ List.mem_flatMap.mpr
        ⟨_, inside, List.mem_singleton_self _⟩) ?_
    cases asked <;> trivial
  · exact (deaf before after silent (logged rfl)).1 trivial
  · exact (deaf before after silent (logged rfl)).2 _ rfl
  · exact opened rfl

end TcpLayerTopJoin
