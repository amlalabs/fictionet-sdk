import TcpLayer.Top.Calls.AnswerHeard
import TcpLayer.Top.Calls.DialOn
import TcpLayer.Top.Calls.SegmentRan
import TcpLayer.Top.Calls.UnheardOver

/-! # What the record of an active OPEN hears when the answer to its SYN arrives

`dial_heard`: TCP is given the `<SYN,ACK>` that acknowledges the SYN of an active OPEN which heard nothing yet. Then all that
the record heard is that answer (`AnswersHeard`), whether TCP takes the segment or leaves it alone, and whether or not the
connection is still open. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpLayerTopInv TcpLayerTopJoin
open fictionet_interface_streams.tcp (TcpName)

set_option autoImplicit false

namespace TcpTop

/-- What a record heard, if it was no ICMP error, is a segment that it took. -/
private theorem segment_of_heard {Message : Type} {nm : Nat} {x : Tagged Message} (heard : Heard x.ev)
    (named : x.pair.isSome = true) (noIcmp : ∀ t e, x.ev ≠ .entry (.icmp t e)) :
    ∃ src dst s, .segment src dst s ∈ x.below nm := by
  obtain ⟨pair, opens, ev⟩ := x
  obtain ⟨p, rfl⟩ := Option.isSome_iff_exists.mp named
  cases ev with
  | entry e =>
    cases e <;> first | exact heard.elim | exact (noIcmp _ _ rfl).elim | exact ⟨_, _, _, by simp [Tagged.below, Ev.below]; exact ⟨rfl, rfl, rfl⟩⟩
  | rebuilt => exact heard.elim
  | _ => exact ⟨_, _, _, by simp [Tagged.below, Ev.below]; exact ⟨rfl, rfl, rfl⟩⟩

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : memory.Config} {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey} {deviceMtu : U32}
  {s s' : Tcp M Bf Rn Rw Ow} {l : List TcpSettleEv} {h : List LayerEvSettle} {nm : TcpName}
  {pair : Lookup.Pair Address} {seq window : Nat}

theorem dial_heard (rel : TcpRel mem laws config key cookieKey deviceMtu s l h) (on : DialOn mem s l nm pair 0 seq window)
    (open_ : ¬ NameClosed mem s nm) {x : SegmentIn} (brought : Brought mem deviceMtu s s' pair x)
    (flags : (parseHeader x.bytes).flags = .ofNat 18) (acks : (parseHeader x.bytes).ack = UInt32.ofNat seq + 1) :
    ∃ es more, TcpRel mem laws config key cookieKey deviceMtu s' (l ++ es) (h ++ more) ∧ (∀ e, .above e ∉ more) ∧
      AnswersHeard (subLog (tcpNameId nm) (toHostLog (project (l ++ es)))) := by
  obtain ⟨⟨now, u, a, src, dst, _, _, evidence, run, reads, pairIs, over, accept, enters⟩, plain⟩ := brought
  obtain ⟨_, _, _, _, opened⟩ := on.opened
  obtain ⟨y, tx, more, went, sent, syn, sequence, -⟩ := on.syn.resolve_left open_
  have silent : ∀ z ∈ subLog (tcpNameId nm) (toHostLog (project l)), ¬ Heard z.ev := by
    simpa using List.countP_eq_zero.mp (Nat.le_zero.mp on.heard)
  obtain ⟨_, ran, ⟨es, rel', -⟩ | ⟨-, -, -, es, rel', -⟩⟩ := taken_or_left_alone now u rel evidence <;>
    obtain ⟨-, rfl⟩ := Library.ok_pair_inj (ran.symm.trans run) <;>
    refine ⟨es, _, rel', by simp, fun z there heard => ?_⟩ <;>
    have took := rel'.1.below <;>
    rw [List.flatMap_append, rel.1.below, tookBelow_append] at took <;>
    have took := (base_below (config := config)).symm.trans (List.append_cancel_left took) <;>
    have rel'' := rel' <;>
    obtain ⟨-, _, base, -⟩ := rel' <;>
    obtain ⟨cs, own, rows, -⟩ := base.witness <;>
    have joined : subLog (tcpNameId nm) (toHostLog (project (l ++ es))) =
      subLog (tcpNameId nm) (toHostLog (project l)) ++ subLog (tcpNameId nm) (toHostLog (project es)) := by
        rw [project_append, toHostLog_append, TcpLayerTopRecoverable.subLog_append]
  all_goals
    have few : (subLog (tcpNameId nm) (toHostLog (project es))).countP (Heard ·.ev) ≤ _ := heard_le_took fun z there =>
      named_of_heard own (mem_subLog (joined ▸ List.mem_append_right _ there))
    have fresh := (List.mem_append.mp (joined ▸ there)).resolve_left fun old => silent z old heard
    have one := List.countP_pos_iff.mpr ⟨z, fresh, decide_eq_true heard⟩
    rw [took] at few
  · have took : (project es).flatMap CallsEv.below = [.host (.segment src dst x)] := by
      rw [took]; simp [tookBelow, reads]
    have entry := mem_subLog fresh
    obtain ⟨_, _, _, came⟩ := segment_of_heard heard (named_of_heard own (mem_subLog there)) fun t e is => by
      have := icmp_below entry is
      rw [took] at this; simp at this
    cases (by simpa [took] using segment_below.mpr ⟨_, entry, came⟩ : _ = _ ∧ _ = _ ∧ _ = _) with | _ a rest => ?_
    obtain ⟨rfl, rfl, rfl⟩ := And.intro a rest
    obtain ⟨r, m, is, rfl⟩ := received_of_sound own (mem_subLog there) came over accept plain
    obtain ⟨k, at_⟩ := List.mem_iff_getElem?.mp fresh
    have before : (subLog (tcpNameId nm) (toHostLog (project (l ++ es)))).take
        ((subLog (tcpNameId nm) (toHostLog (project l))).length + k) =
      subLog (tcpNameId nm) (toHostLog (project l)) ++ (subLog (tcpNameId nm) (toHostLog (project es))).take k := by
      rw [joined, List.take_length_add_append]
    refine ⟨r, m, is, answer_heard own base.only_logged base.clock_inv.device_mtu_range (base.opened.first _)
      (rows.listen_start_clean _ (mem_names_of_conn_mem (mem_subLog there)))
      (joined ▸ List.mem_append_left _ (mem_subLog_of_entry opened))
      (fun w inside => (dial_shaped rel'' (by
        rw [project_append, toHostLog_append]; exact List.mem_append_left _ opened) w inside).1)
      (place := by rw [joined, List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]; exact at_) is
      (fun w inside r' m' heard' => ?_) (before ▸ List.mem_append_left _ (mem_subLog_of_entry went)) sent syn evidence reads
      came enters plain flags (by rw [acks, sequence])⟩
    rcases List.mem_append.mp (before ▸ inside) with old | new
    · exact silent w old (heard' ▸ trivial)
    · have here := List.countP_pos_iff.mpr ⟨w, new, decide_eq_true (heard' ▸ trivial : Heard w.ev)⟩
      have last : z ∈ (subLog (tcpNameId nm) (toHostLog (project es))).drop k :=
        List.mem_of_getElem? (i := 0) (by rw [List.getElem?_drop, Nat.add_zero]; exact at_)
      have there' := List.countP_pos_iff.mpr ⟨z, last, decide_eq_true heard⟩
      have both := List.countP_append (p := fun z : Tagged Msg => decide (Heard z.ev))
        (l₁ := (subLog (tcpNameId nm) (toHostLog (project es))).take k) (l₂ := (subLog (tcpNameId nm) (toHostLog (project es))).drop k)
      rw [List.take_append_drop] at both
      simp [tookBelow, reads, FromPeer] at few
      omega
  · simp [tookBelow] at few; omega

#print axioms dial_heard

end TcpTop
