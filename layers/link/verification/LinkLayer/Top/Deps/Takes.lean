import LinkLayer.Inv.State.Invariant
import LinkLayer.Inv.State.Memory
import LinkLayer.Inv.State.NewTick
import LinkLayer.Inv.State.Ring
import LinkLayer.Lemmas.Nd.Core.Apply6Repair
import LinkLayer.Lemmas.Nd.Core.Lengths
import LinkLayer.Lemmas.Nd.Wire.EmitDad
import LinkLayer.Lemmas.Nd.Wire.NextDue
import LinkLayer.Lemmas.Nd.Wire.Write
import LinkLayer.Lemmas.Progress.Deadline
import LinkLayer.Lemmas.Progress.OnTime
import LinkLayer.Lemmas.Progress.Weight
import LinkLayer.Lemmas.StationSend
import LinkLayer.Lemmas.WakeProgress.Burst
import LinkLayer.Lemmas.WakeProgress.PruneOwed
import LinkLayer.Lemmas.WakeProgress.Rank
import LinkLayer.Step.Arp.Free
import LinkLayer.Step.Nd.Wire
import LinkLayer.Top.Deps.Macros
import LinkLayer.Top.Deps.SilentAt
import LinkLayer.Record.Clause.Calls
import LinkLayer.Record.Clause.Own
import LinkLayer.Lemmas.Progress.StateAgree
import LinkLayer.Top.Deps.SilentAtRuns

/-! # Top-level RFC refinement proof for `Link<Arrays>`

This file: `unsent_run_of_emit_run`, `nd_ready_len_zero_of_nd`, `nd_ready_len_zero_with_due`, `nd_na_len_le_96`, `countP_set_local`, `sum_map_set_local`, and more. -/
open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkLayerState LinkLayerArp
open _root_.Link.Eth _root_.Link.Nd _root_.Link.Nd.Host

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedVariables false

namespace LinkLayerTop

theorem unsent_run_of_emit_run {c : _root_.Link.Calls.Config}
    {q q' : _root_.Link.Calls.State} {es : List _root_.Link.Calls.Ev} {w : _root_.Link.Bytes}
    {t : Nat}
    (hrun : Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c) es q')
    (hb : es.flatMap (_root_.Link.Calls.rfc c).below = [])
    (ha : es.flatMap (_root_.Link.Calls.rfc c).above = [])
    (hu : es.flatMap (_root_.Link.Calls.rfc c).up = [])
    (hd : es.flatMap (_root_.Link.Calls.rfc c).down = [.frame w])
    (ht : ∀ e ∈ es, (_root_.Link.Calls.rfc c).time e = none ∨ (_root_.Link.Calls.rfc c).time e = some t)
    (hnd : FramesNotDad c es)
    (f : fictionet_interface_datagrams.SendRefusal) :
    ∃ es', UnsentRunOfEmitRunPost c q q' t f es' := by
  induction hrun with
  | nil _ => simp at hd
  | snoc hpre hstep ih =>
    rename_i l0 q0 q1 e0
    simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.append_eq_nil_iff] at hb ha hu
    simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil] at hd
    have ht_pre : ∀ e ∈ l0, (_root_.Link.Calls.rfc c).time e = none ∨ (_root_.Link.Calls.rfc c).time e = some t :=
      fun e he => ht e (List.mem_append_left _ he)
    have ht_e0 := ht e0 (List.mem_append_right _ (List.mem_singleton_self _))
    cases hd0 : (_root_.Link.Calls.rfc c).down e0 with
    | nil =>
      rw [hd0, List.append_nil] at hd
      obtain ⟨es0', hrun0', hb0', ha0', hu0', hd0', ht0'⟩ := ih hb.1 ha.1 hu.1 hd ht_pre
        (fun e he => hnd e (List.mem_append_left _ he))
      refine ⟨es0' ++ [e0], { runs := .snoc hrun0' hstep,
                              below_eq := ?_,
                              above_nil := ?_,
                              up_nil := ?_,
                              down_eq := ?_,
                              time_ok := ?_ }⟩
      · simp [List.flatMap_append, hb0', hb.2]
      · simp [List.flatMap_append, ha0', ha.2]
      · simp [List.flatMap_append, hu0', hu.2]
      · simp [List.flatMap_append, hd0', hd0]
      · intro e he
        rcases List.mem_append.mp he with h1 | h2
        · exact ht0' e h1
        · rw [List.mem_singleton] at h2; subst h2; exact ht_e0
    | cons d0 ds0 =>
      rw [hd0] at hd
      have hlen := congrArg List.length hd
      simp only [List.length_append, List.length_cons, List.length_nil] at hlen
      have hpre_d : l0.flatMap (_root_.Link.Calls.rfc c).down = [] :=
        List.eq_nil_of_length_eq_zero (by omega)
      have hds0 : ds0 = [] := List.eq_nil_of_length_eq_zero (by omega)
      rw [hpre_d, hds0, List.nil_append, List.cons.injEq] at hd
      have hd0' : (_root_.Link.Calls.rfc c).down e0 = [.frame w] := by rw [hd0, hd.1, hds0]
      obtain ⟨d, hstep', hbe', hae', hue', hde', hte'⟩ :=
        ownRefused_of_step hstep
          (hnd e0 (List.mem_append_right _ (List.mem_singleton_self _)) (by rw [hd0']; simp))
          hb.2 ha.2 hu.2 hd0' f
      refine ⟨l0 ++ [.deviceRefusedOwn (readSendRefusal f) d], { runs := .snoc hpre hstep',
                                                                 below_eq := ?_,
                                                                 above_nil := ?_,
                                                                 up_nil := ?_,
                                                                 down_eq := ?_,
                                                                 time_ok := ?_ }⟩
      · simp [List.flatMap_append, hb.1, hbe']
      · simp [List.flatMap_append, ha.1, hae']
      · simp [List.flatMap_append, hu.1, hue']
      · simp [List.flatMap_append, hpre_d, hde']
      · intro e he
        rcases List.mem_append.mp he with h1 | h2
        · exact ht_pre e h1
        · rw [List.mem_singleton] at h2; subst h2; rw [hte']; exact ht_e0

theorem nd_ready_len_zero_of_nd (s next : ArrayLink) (now : U64)
    (same : next.nd = s.nd)
    (hown : s.nd.own_len.val ≤ 4)
    (hzero : discovery.Link.nd_ready_len Mem s now = ok 0#usize) :
    discovery.Link.nd_ready_len Mem next now = ok 0#usize := by
  have nextOwn : next.nd.own_len.val ≤ 4 := by rw [same]; exact hown
  obtain ⟨len1, dad1, ns1, src1, rs1, nd_ready_len_post⟩ :=
    LinkLayerNdWire.nd_ready_len_spec s now hown
  have hdad1 := nd_ready_len_post.dad_run
  have hns1 := nd_ready_len_post.ns_run
  have hsrc1 := nd_ready_len_post.assigned
  have hrs1 := nd_ready_len_post.rs_run
  have hrl1 := nd_ready_len_post.len_run
  have hiff1 := nd_ready_len_post.len_zero_iff
  rw [hzero, ok.injEq] at hrl1; subst hrl1
  obtain ⟨hdad1_eq, hns1_eq, hrs1_f⟩ := hiff1.mp rfl
  obtain ⟨dad1', ready_dad_post⟩ := LinkLayerNdWire.ready_dad_spec s now hown
  have hdad1' := ready_dad_post.run
  have hdad1_all := ready_dad_post.before
  rw [hdad1, ok.injEq] at hdad1'; subst hdad1'
  obtain ⟨ns1', src1', ready_ns_post⟩ := LinkLayerNdWire.ready_ns_spec s now hown
  have hsrc1' := ready_ns_post.assigned
  have hns1' := ready_ns_post.run
  have hns1_all := ready_ns_post.none
  rw [hsrc1, ok.injEq] at hsrc1'; subst hsrc1'; rw [hns1, ok.injEq] at hns1'; subst hns1'
  obtain ⟨rs1', hrs1', hrs1_iff⟩ := LinkLayerNdWire.ready_rs_spec s now
  rw [hrs1, ok.injEq] at hrs1'; subst hrs1'
  obtain ⟨len2, dad2, ns2, src2, rs2, nd_ready_len_post⟩ :=
    LinkLayerNdWire.nd_ready_len_spec next now nextOwn
  have hdad2 := nd_ready_len_post.dad_run
  have hns2 := nd_ready_len_post.ns_run
  have hsrc2 := nd_ready_len_post.assigned
  have hrs2 := nd_ready_len_post.rs_run
  have hrl2 := nd_ready_len_post.len_run
  have hiff2 := nd_ready_len_post.len_zero_iff
  obtain ⟨dad2', ready_dad_post⟩ := LinkLayerNdWire.ready_dad_spec next now nextOwn
  have hdad2' := ready_dad_post.run
  have hdad2_le := ready_dad_post.le
  have hdad2_lt := ready_dad_post.found
  rw [hdad2, ok.injEq] at hdad2'; subst hdad2'
  have hdad2_eq : dad2.val = next.nd.own_len.val := by
    by_contra hne
    have hlt : dad2.val < next.nd.own_len.val := by omega
    obtain ⟨o, ho, hst, hsent, hlast⟩ := hdad2_lt hlt
    have inside : dad2.val < dad1.val := by rw [hdad1_eq, ← same]; exact hlt
    apply hdad1_all dad2.val inside o (by rwa [same] at ho)
    exact ⟨hst, by rwa [same] at hsent, by rwa [same] at hlast⟩
  obtain ⟨ns2', src2', ready_ns_post⟩ := LinkLayerNdWire.ready_ns_spec next now nextOwn
  have hsrc2' := ready_ns_post.assigned
  have hns2' := ready_ns_post.run
  have hns2_le := ready_ns_post.idx_le
  have hns2_lt := ready_ns_post.found
  rw [hsrc2, ok.injEq] at hsrc2'; subst hsrc2'; rw [hns2, ok.injEq] at hns2'; subst hns2'
  have hsrc_eq : src2 = src1 := by
    rw [same, hsrc1, ok.injEq] at hsrc2; exact hsrc2.symm
  have hns2_eq : ns2.val = 8 := by
    by_contra hne
    have hlt : ns2.val < 8 := by change ns2.val ≤ 8 at hns2_le; omega
    obtain ⟨hsnz, n, hn, hpred⟩ := hns2_lt hlt
    rcases hns1_all hns1_eq with hs0 | hnone
    · exact hsnz (hsrc_eq.trans hs0)
    · apply hnone ns2.val hlt n (by rwa [same] at hn)
      simpa only [LinkLayerNdWire.nsReadyPred, same] using hpred
  obtain ⟨rs2', hrs2', hrs2_iff⟩ := LinkLayerNdWire.ready_rs_spec next now
  rw [hrs2, ok.injEq] at hrs2'; subst hrs2'
  have hrs2_f : rs2 = false := by
    cases h : rs2 with
    | false => rfl
    | true =>
      have hp := hrs2_iff.mp h
      have ht := hrs1_iff.mpr (by simpa only [LinkLayerNdWire.rsReadyPred, same] using hp)
      rw [hrs1_f] at ht; cases ht
  have hlen2_0 : len2.val = 0 := hiff2.mpr ⟨hdad2_eq, hns2_eq, hrs2_f⟩
  rw [hrl2]; congr 1; exact UScalar.eq_of_val_eq hlen2_0

private theorem nd_ready_len_zero_with_due (s : ArrayLink) (d now : U64)
    (hown : s.nd.own_len.val ≤ 4)
    (hzero : discovery.Link.nd_ready_len Mem s now = ok 0#usize) :
    discovery.Link.nd_ready_len Mem { s with due := d } now = ok 0#usize :=
  nd_ready_len_zero_of_nd s { s with due := d } now rfl hown hzero

theorem nd_na_len_le_96 (out_nd : ndwire.NdOut) (n_len : Usize)
    (hhdr : ∃ r s o target, out_nd.header = .NeighborAdvertisement r s o target)
    (hn : fictionet_layer_link.Link.owed_len_of Mem (.Nd out_nd) = ok n_len) :
    n_len.val ≤ 96 := by
  obtain ⟨r, s, o, target, hhdr⟩ := hhdr
  unfold fictionet_layer_link.Link.owed_len_of at hn
  dsimp only at hn
  unfold ndwire.packet_len ndwire.fixed_len at hn
  rw [hhdr] at hn
  have h40 : ndwire.IPV6_HEADER.val = 40 := by simp [ndwire.IPV6_HEADER]
  have h14 : HEADER.val = 14 := by simp [HEADER]
  have h0 : (0#usize).val = 0 := rfl
  have h8 : (8#usize).val = 8 := rfl
  have h24 : (24#usize).val = 24 := rfl
  cases hopt : out_nd.option with
  | Nothing =>
    rw [hopt] at hn; dsimp only at hn; simp only [Std.bind_ok] at hn
    obtain ⟨i1, hi1, hi1v⟩ := LinkStationSend.ok_of_spec
      (Usize.add_spec (x := ndwire.IPV6_HEADER) (y := 24#usize) (by scalar_tac))
    rw [hi1, Std.bind_ok] at hn
    obtain ⟨pl, hpl, hplv⟩ := LinkStationSend.ok_of_spec
      (Usize.add_spec (x := i1) (y := 0#usize) (by scalar_tac))
    rw [hpl, Std.bind_ok] at hn
    obtain ⟨n', hn', hn'v⟩ := LinkStationSend.ok_of_spec
      (Usize.add_spec (x := HEADER) (y := pl) (by scalar_tac))
    rw [hn', ok.injEq] at hn; subst hn; omega
  | Source | Target =>
    rw [hopt] at hn; dsimp only at hn; simp only [Std.bind_ok] at hn
    obtain ⟨i1, hi1, hi1v⟩ := LinkStationSend.ok_of_spec
      (Usize.add_spec (x := ndwire.IPV6_HEADER) (y := 24#usize) (by scalar_tac))
    rw [hi1, Std.bind_ok] at hn
    obtain ⟨pl, hpl, hplv⟩ := LinkStationSend.ok_of_spec
      (Usize.add_spec (x := i1) (y := 8#usize) (by scalar_tac))
    rw [hpl, Std.bind_ok] at hn
    obtain ⟨n', hn', hn'v⟩ := LinkStationSend.ok_of_spec
      (Usize.add_spec (x := HEADER) (y := pl) (by scalar_tac))
    rw [hn', ok.injEq] at hn; subst hn; omega

theorem countP_set_local {α : Type*} (p : α → Bool) :
    ∀ (l : List α) (i : Nat) (v : α) (hi : i < l.length),
      (l.set i v).countP p + (if p (l[i]'hi) then 1 else 0) = l.countP p + (if p v then 1 else 0)
  | [], _, _, hi => absurd hi (Nat.not_lt_zero _)
  | x :: xs, 0, v, _ => by simp only [List.set_cons_zero, List.countP_cons, List.getElem_cons_zero]; omega
  | x :: xs, i + 1, v, hi => by
    have ih := countP_set_local p xs i v (Nat.lt_of_succ_lt_succ hi)
    simp only [List.set_cons_succ, List.countP_cons, List.getElem_cons_succ] at ih ⊢
    omega

theorem sum_map_set_local {α : Type*} (f : α → Nat) :
    ∀ (l : List α) (i : Nat) (v : α) (hi : i < l.length),
      ((l.set i v).map f).sum + f (l[i]'hi) = (l.map f).sum + f v
  | [], _, _, hi => absurd hi (Nat.not_lt_zero _)
  | x :: xs, 0, v, _ => by simp only [List.set_cons_zero, List.map_cons, List.sum_cons, List.getElem_cons_zero]; omega
  | x :: xs, i + 1, v, hi => by
    have ih := sum_map_set_local f xs i v (Nat.lt_of_succ_lt_succ hi)
    simp only [List.set_cons_succ, List.map_cons, List.sum_cons, List.getElem_cons_succ] at ih ⊢
    omega

theorem bind_ok_elim {α β : Type} {m : Result α} {f : α → Result β} {y : β}
    (h : (m >>= f) = ok y) : ∃ x, m = ok x ∧ f x = ok y := by
  cases hm : m with
  | vis _ _ => simp [hm] at h
  | div => simp [hm] at h
  | ret x => exact ⟨x, rfl, by simpa [hm] using h⟩

end LinkLayerTop
