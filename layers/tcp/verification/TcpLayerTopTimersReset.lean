import TcpLayerTopInv
import TcpLayerStepClock
import TcpLayerTopTimersDeferred
import TcpLayerTopTimersChosen
import TcpLayerTopTimersTickReadsEntries
import TcpLayerTopRecoverableOnTime
import TcpLayerDispatch
import TcpLayerHost

/-! # Phase 4: `step_clock`, `deferred`, `offer_reset`, and `Prepared.Reset` `emit`/`unsent`

All same-host-log Phase 4 transitions (`toHostLog (l ++ es) = toHostLog l`):
* General `NonDecreasing`, `latest`, `At`, and `Kept` append lemmas.
* `step_clock_rel`: `Tcp.step_clock` preserves `TcpTopRel` + `r.At` + `OnTime`.
* `deferred_reset_rel`: `Layer.deferred` on `Prepared.Reset`.
* `deferred_row_rel`: `Layer.deferred` on `Prepared.Row at_`.
* `offer_reset_rel`: `Tcp.offer_reset` flushing a closed row's `Reset.Owed` into `self.owed`.
* `emit_reset_rel` & `unsent_reset_rel`: `Layer.emit` & `Layer.unsent` on `Prepared.Reset`.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopTimersDeferred (rmi_with deferred_bit_iff u8_bne_zero_iff)
open TcpLayerTopTimersChosen (deferRow deferred_chosen_reset deferred_chosen_row)
open TcpLayerStepClock (stepped effNow step_clock_eq effNow_val stepped_clock)
open TcpLayerTopRecoverable (onTime_of_rel_same_host ackDeferredBelow_append_right)
open TcpLayerTopTimersTickReads (extendMany extendMany_log)
open TcpLayerScoreboard (ok_inj bind_ok_inv add_ok sub_ok ok_of_spec)

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option quotPrecheck false

namespace TcpLayerTopTimersReset

/-! ## General `NonDecreasing`, `latest`, `At`, and `Kept` helpers -/

section Helpers

theorem latest_ge_of_mem {E B U W D : Type} (r : Rfc E B U W D) {l : List E} {e : E} {t : Nat}
    (hmem : e ∈ l) (ht : r.time e = some t) : t ≤ r.latest l := by
  induction l with
  | nil => cases hmem
  | cons a rest ih =>
    simp only [Rfc.latest]
    rcases List.mem_cons.1 hmem with rfl | hrest
    · rw [ht]; exact Nat.le_max_left _ _
    · exact le_trans (ih hrest) (Nat.le_max_right _ _)

theorem latest_append {E B U W D : Type} (r : Rfc E B U W D) (l₁ l₂ : List E) :
    r.latest (l₁ ++ l₂) = max (r.latest l₁) (r.latest l₂) := by
  induction l₁ with
  | nil => simp [Rfc.latest]
  | cons a rest ih =>
    simp only [List.cons_append, Rfc.latest, ih, Nat.max_assoc]

theorem latest_singleton {E B U W D : Type} (r : Rfc E B U W D) (e : E) (t : Nat)
    (ht : r.time e = some t) : r.latest [e] = t := by
  simp [Rfc.latest, ht]

theorem nonDecreasing_append_singleton {l : List (CallsEv Msg)} {ev : CallsEv Msg} {t : Nat}
    (hnd : NonDecreasing l)
    (hle : ∀ e ∈ l, ∀ ta, e.time = some ta → ta ≤ t)
    (hev : ev.time = some t) :
    NonDecreasing (l ++ [ev]) := by
  unfold NonDecreasing at hnd ⊢
  rw [List.pairwise_append]
  refine ⟨hnd, List.pairwise_singleton _ _, ?_⟩
  intro a ha b hb ta tb hta htb
  simp only [List.mem_singleton] at hb
  subst hb
  rw [hev] at htb
  obtain rfl := Option.some.inj htb
  exact hle a ha ta hta

theorem calls_time_le_clock {M Bf Rn Rw Ow Ls : Type} {mem : memory.Memory M Bf Rn Rw Ow Ls}
    {laws : TcpStorageLaws mem} {receiveBytes : Usize} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow Ls} {l : List (CallsEv Msg)}
    (hClk : ClockInv mem laws receiveBytes key s l) :
    ∀ e ∈ l, ∀ ta, e.time = some ta → ta ≤ s.clock.val := by
  intro e he ta hta
  rw [hClk.clock_eq]
  exact latest_ge_of_mem (tcpHostForm receiveBytes key) he hta

theorem effNow_eq_clock {M Bf Rn Rw Ow Ls : Type} {mem : memory.Memory M Bf Rn Rw Ow Ls}
    {laws : TcpStorageLaws mem} {receiveBytes : Usize} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow Ls} {l : List (CallsEv Msg)} (now : U64)
    (hClk : ClockInv mem laws receiveBytes key s l) :
    (effNow s now).val = (tcpHostForm receiveBytes key).clock l now := by
  rw [effNow_val, hClk.clock_eq]
  rfl

theorem kept_append_same_host_silent {receiveBytes : Usize} {key : Std.Array U8 32#usize}
    {l : List (CallsEv Msg)} {h : List LayerEv} {ev : CallsEv Msg}
    (hKept : Kept (tcpHostForm receiveBytes key) tcpReading l h)
    (hhost : toHostLog [ev] = [])
    (hbelow : ev.below = [])
    (habove : ev.above = [])
    (hup : ev.up = [])
    (hdown : ev.down = [])
    (howed : ∃ ost', owedState (l ++ [ev]) = some ost')
    (hprs : ∃ prs', pendingReports (l ++ [ev]) = some prs')
    (hnd : NonDecreasing (l ++ [ev])) :
    Kept (tcpHostForm receiveBytes key) tcpReading (l ++ [ev]) h := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have hostEq : toHostLog (l ++ [ev]) = toHostLog l := by
      simp only [toHostLog_append, hhost, List.append_nil]
    refine ⟨?_, howed, hprs, hnd, ?_, ?_⟩
    · rw [hostEq]
      exact hKept.allowed.1
    · apply unmatchedIcmpOk_append hKept.allowed.2.2.2.2.1
      intro event mem t feedback eq
      simp only [List.mem_singleton] at mem
      rw [mem] at eq
      rw [eq] at hbelow
      cases hbelow
    · simpa only [HostChallengeThrottleOk, hostEq] using hKept.allowed.2.2.2.2.2
  · rw [List.flatMap_append]
    change l.flatMap CallsEv.below ++ (ev.below ++ []) = _
    rw [hbelow, List.append_nil, List.append_nil]
    exact hKept.below
  · rw [List.flatMap_append]
    change l.flatMap CallsEv.above ++ (ev.above ++ []) = _
    rw [habove, List.append_nil, List.append_nil]
    exact hKept.above
  · change List.Forall₂ tcpReading.up (ups h) ((l ++ [ev]).flatMap CallsEv.up)
    rw [List.flatMap_append]
    change List.Forall₂ tcpReading.up (ups h) (l.flatMap CallsEv.up ++ (ev.up ++ []))
    rw [hup, List.append_nil, List.append_nil]
    exact hKept.up
  · change List.Forall₂ tcpReading.down (downs h) ((l ++ [ev]).flatMap CallsEv.down)
    rw [List.flatMap_append]
    change List.Forall₂ tcpReading.down (downs h) (l.flatMap CallsEv.down ++ (ev.down ++ []))
    rw [hdown, List.append_nil, List.append_nil]
    exact hKept.down

private theorem forall2_append {α β : Type} {R : α → β → Prop} {l₁ l₂ : List α} {r₁ r₂ : List β}
    (h1 : List.Forall₂ R l₁ r₁) (h2 : List.Forall₂ R l₂ r₂) :
    List.Forall₂ R (l₁ ++ l₂) (r₁ ++ r₂) := by
  induction h1 with
  | nil => exact h2
  | cons hr _ ih => exact List.Forall₂.cons hr ih

theorem kept_append_down_unit {receiveBytes : Usize} {key : Std.Array U8 32#usize}
    {l : List (CallsEv Msg)} {h : List LayerEv} {ev : CallsEv Msg}
    {rq : fictionet_interface_datagrams.IpSend U32 Unit} {octets : List U8} {d : Down}
    (hKept : Kept (tcpHostForm receiveBytes key) tcpReading l h)
    (hhost : toHostLog [ev] = [])
    (hbelow : ev.below = [])
    (habove : ev.above = [])
    (hup : ev.up = [])
    (hdown : ev.down = [d])
    (hrd : tcpReading.down (.unit rq octets) d)
    (howed : ∃ ost', owedState (l ++ [ev]) = some ost')
    (hprs : ∃ prs', pendingReports (l ++ [ev]) = some prs')
    (hnd : NonDecreasing (l ++ [ev])) :
    Kept (tcpHostForm receiveBytes key) tcpReading (l ++ [ev]) (h ++ [.down (.unit rq octets)]) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have hostEq : toHostLog (l ++ [ev]) = toHostLog l := by
      simp only [toHostLog_append, hhost, List.append_nil]
    refine ⟨?_, howed, hprs, hnd, ?_, ?_⟩
    · rw [hostEq]
      exact hKept.allowed.1
    · apply unmatchedIcmpOk_append hKept.allowed.2.2.2.2.1
      intro event mem t feedback eq
      simp only [List.mem_singleton] at mem
      rw [mem] at eq
      rw [eq] at hbelow
      cases hbelow
    · simpa only [HostChallengeThrottleOk, hostEq] using hKept.allowed.2.2.2.2.2
  · rw [List.flatMap_append, tookBelow_append]
    change l.flatMap CallsEv.below ++ (ev.below ++ []) = tookBelow tcpReading [] h ++ ([] ++ [])
    rw [hbelow, List.append_nil, List.append_nil, List.append_nil]
    exact hKept.below
  · rw [List.flatMap_append, tookAbove_append]
    change l.flatMap CallsEv.above ++ (ev.above ++ []) = tookAbove tcpReading [] h ++ ([] ++ [])
    rw [habove, List.append_nil, List.append_nil, List.append_nil]
    exact hKept.above
  · change List.Forall₂ tcpReading.up (ups (h ++ [.down (.unit rq octets)]))
      ((l ++ [ev]).flatMap CallsEv.up)
    rw [ups_append, List.flatMap_append]
    simp only [ups_cons, asUp_down, Option.toList_none, List.nil_append]
    change List.Forall₂ tcpReading.up (ups h ++ []) (l.flatMap CallsEv.up ++ (ev.up ++ []))
    rw [hup, List.append_nil, List.append_nil, List.append_nil]
    exact hKept.up
  · change List.Forall₂ tcpReading.down (downs (h ++ [.down (.unit rq octets)]))
      ((l ++ [ev]).flatMap CallsEv.down)
    rw [downs_append, List.flatMap_append]
    simp only [downs_cons, asDown_down, Option.toList_some, List.singleton_append]
    change List.Forall₂ tcpReading.down (downs h ++ [.unit rq octets])
      (l.flatMap CallsEv.down ++ (ev.down ++ []))
    rw [hdown, List.append_nil]
    exact forall2_append hKept.down (List.Forall₂.cons hrd List.Forall₂.nil)

theorem kept_append_down_unsent {receiveBytes : Usize} {key : Std.Array U8 32#usize}
    {l : List (CallsEv Msg)} {h : List LayerEv} {ev : CallsEv Msg}
    {rq : fictionet_interface_datagrams.IpSend U32 Unit} {f : Nr} {d : Down}
    (hKept : Kept (tcpHostForm receiveBytes key) tcpReading l h)
    (hhost : toHostLog [ev] = [])
    (hbelow : ev.below = [.sendError (tcpIpRefusalOf f)])
    (habove : ev.above = [])
    (hup : ev.up = [])
    (hdown : ev.down = [d])
    (hrd : tcpReading.down (.request rq) d)
    (howed : ∃ ost', owedState (l ++ [ev]) = some ost')
    (hprs : ∃ prs', pendingReports (l ++ [ev]) = some prs')
    (hnd : NonDecreasing (l ++ [ev])) :
    Kept (tcpHostForm receiveBytes key) tcpReading (l ++ [ev])
      (h ++ [.down (.request rq), .unsent f]) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have hostEq : toHostLog (l ++ [ev]) = toHostLog l := by
      simp only [toHostLog_append, hhost, List.append_nil]
    refine ⟨?_, howed, hprs, hnd, ?_, ?_⟩
    · rw [hostEq]
      exact hKept.allowed.1
    · apply unmatchedIcmpOk_append hKept.allowed.2.2.2.2.1
      intro event mem t feedback eq
      simp only [List.mem_singleton] at mem
      rw [mem] at eq
      rw [eq] at hbelow
      cases hbelow
    · simpa only [HostChallengeThrottleOk, hostEq] using hKept.allowed.2.2.2.2.2
  · rw [List.flatMap_append, tookBelow_append]
    change l.flatMap CallsEv.below ++ (ev.below ++ []) =
      tookBelow tcpReading [] h ++ ([] ++ ([CallsBelow.sendError (tcpIpRefusalOf f)] ++ []))
    rw [hbelow, List.append_nil, List.nil_append]
    exact congrArg (· ++ [CallsBelow.sendError (tcpIpRefusalOf f)]) hKept.below
  · rw [List.flatMap_append, tookAbove_append]
    change l.flatMap CallsEv.above ++ (ev.above ++ []) =
      tookAbove tcpReading [] h ++ ([] ++ ([] ++ []))
    rw [habove]
    simp only [List.append_nil]
    exact hKept.above
  · change List.Forall₂ tcpReading.up (ups (h ++ [.down (.request rq), .unsent f]))
      ((l ++ [ev]).flatMap CallsEv.up)
    rw [ups_append, List.flatMap_append]
    simp only [ups_cons, asUp_down, asUp_unsent, Option.toList_none, List.nil_append]
    change List.Forall₂ tcpReading.up (ups h ++ []) (l.flatMap CallsEv.up ++ (ev.up ++ []))
    rw [hup, List.append_nil, List.append_nil, List.append_nil]
    exact hKept.up
  · change List.Forall₂ tcpReading.down (downs (h ++ [.down (.request rq), .unsent f]))
      ((l ++ [ev]).flatMap CallsEv.down)
    rw [downs_append, List.flatMap_append]
    simp only [downs_cons, asDown_down, asDown_unsent, Option.toList_some, Option.toList_none,
      List.nil_append, List.singleton_append]
    change List.Forall₂ tcpReading.down (downs h ++ [.request rq])
      (l.flatMap CallsEv.down ++ (ev.down ++ []))
    rw [hdown, List.append_nil]
    exact forall2_append hKept.down (List.Forall₂.cons hrd List.Forall₂.nil)

private theorem rmi_same_host {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    (lwB : PoolProofs.Lawful bR bM) (lwE : PoolProofs.Lawful eR eM)
    {l l' : List (CallsEv Msg)} {nm : Nat} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (hsame : toHostLog l' = toHostLog l)
    (hm : RowMatchesInc lwB lwE l nm row inc) :
    RowMatchesInc lwB lwE l' nm row inc :=
  { hm with
    in_names := by rw [hsame]; exact hm.in_names
    listen_sync := fun hlis => by
      have ⟨h1, h2, h3⟩ := hm.listen_sync hlis
      exact ⟨h1, h2, by rw [hsame]; exact h3⟩
    syn_recv_listen_carried := fun h1 h2 h3 => by
      obtain ⟨c1, c2, c3, c4, c5, c6⟩ := hm.syn_recv_listen_carried h1 h2 h3
      exact ⟨c1, c2, c3, c4, by rw [hsame]; exact c5, c6⟩ }

theorem recoverable_back_of_own {receiveBytes : Usize} {key : Std.Array U8 32#usize}
    {l : List (CallsEv Msg)} {ev : CallsEv Msg} {t : Nat}
    (hown : (tcpHostForm receiveBytes key).Own ev)
    (hev_t : ev.time = some t)
    (hle : (tcpHostForm receiveBytes key).latest l ≤ t)
    (hrec : (tcpHostForm receiveBytes key).Recoverable (l ++ [ev])
      ((tcpHostForm receiveBytes key).latest (l ++ [ev]))) :
    (tcpHostForm receiveBytes key).Recoverable l ((tcpHostForm receiveBytes key).latest l) := by
  obtain ⟨ext, hex_own, hex_from, hex_fin⟩ := hrec
  have hlat : (tcpHostForm receiveBytes key).latest (l ++ [ev]) = t := by
    rw [latest_append, latest_singleton _ _ t hev_t]; omega
  refine ⟨ev :: ext, ?_, ?_, ?_⟩
  · intro e he
    rcases List.mem_cons.1 he with rfl | hmem
    · exact hown
    · exact hex_own e hmem
  · intro e he t' ht'
    rcases List.mem_cons.1 he with rfl | hmem
    · change e.time = some t' at ht'
      rw [hev_t] at ht'; obtain rfl := Option.some.inj ht'; exact hle
    · exact le_trans hle (hlat ▸ hex_from e hmem t' ht')
  · simpa [List.append_assoc] using hex_fin

private theorem nonDecreasing_swap_same_time {l ext : List (CallsEv Msg)} {e1 e2 : CallsEv Msg}
    (ht : e1.time = e2.time) (h : NonDecreasing (l ++ e1 :: ext)) :
    NonDecreasing (l ++ e2 :: ext) := by
  unfold NonDecreasing at h ⊢
  rw [List.pairwise_append, List.pairwise_cons] at h ⊢
  refine ⟨h.1, ⟨?_, h.2.1.2⟩, ?_⟩
  · intro b hb ta tb hta htb
    exact h.2.1.1 b hb ta tb (ht.symm ▸ hta) htb
  · intro a ha b hb ta tb hta htb
    rcases List.mem_cons.1 hb with rfl | hmem
    · exact h.2.2 a ha e1 List.mem_cons_self ta tb hta (ht ▸ htb)
    · exact h.2.2 a ha b (List.mem_cons_of_mem _ hmem) ta tb hta htb

theorem recoverable_back_of_equiv_own {receiveBytes : Usize} {key : Std.Array U8 32#usize}
    {l : List (CallsEv Msg)} {ev ev' : CallsEv Msg} {t : Nat}
    (hown' : (tcpHostForm receiveBytes key).Own ev')
    (ht : ev.time = some t) (ht' : ev'.time = some t)
    (hle : (tcpHostForm receiveBytes key).latest l ≤ t)
    (hhost : toHostLog [ev'] = toHostLog [ev])
    (howed : ∀ st, owedStep st ev' = owedStep st ev)
    (hrep : ∀ prs, reportsStep prs ev' = reportsStep prs ev)
    (hnodef : ∀ t0 nm, ev ≠ .deferred t0 nm ∧ ev' ≠ .deferred t0 nm)
    (hrec : (tcpHostForm receiveBytes key).Recoverable (l ++ [ev])
      ((tcpHostForm receiveBytes key).latest (l ++ [ev]))) :
    (tcpHostForm receiveBytes key).Recoverable l ((tcpHostForm receiveBytes key).latest l) := by
  obtain ⟨ext, hex_own, hex_from, ⟨cs, hR, hack, hlive⟩, howed_fin, hprs_fin, hnd_fin, icmp_fin, challenge_fin⟩ := hrec
  have hlat : (tcpHostForm receiveBytes key).latest (l ++ [ev]) = t := by
    rw [latest_append, latest_singleton _ _ t ht]; omega
  have hdef_iff : ∀ nm rx, AckDeferredBelow (l ++ ev' :: ext) nm rx ↔
      AckDeferredBelow ((l ++ [ev]) ++ ext) nm rx := by
    intro nm rx
    simp only [AckDeferredBelow, List.append_assoc, List.singleton_append, List.mem_append, List.mem_cons]
    constructor <;> rintro ⟨td, hmem, h1, h2⟩ <;> refine ⟨td, ?_, h1, h2⟩
    · rcases hmem with h | h | h
      · exact Or.inl h
      · exact absurd h.symm (hnodef td nm).2
      · exact Or.inr (Or.inr h)
    · rcases hmem with h | h | h
      · exact Or.inl h
      · exact absurd h.symm (hnodef td nm).1
      · exact Or.inr (Or.inr h)
  have hhost_eq : toHostLog (l ++ ev' :: ext) = toHostLog ((l ++ [ev]) ++ ext) := by
    have : l ++ ev' :: ext = l ++ [ev'] ++ ext := by simp
    rw [this, toHostLog_append, toHostLog_append, toHostLog_append, toHostLog_append, hhost]
  have howed_eq : owedState (l ++ ev' :: ext) = owedState ((l ++ [ev]) ++ ext) := by
    have : l ++ ev' :: ext = l ++ [ev'] ++ ext := by simp
    rw [this]; unfold owedState
    rw [owedFrom_append, owedFrom_append, owedFrom_append, owedFrom_append]
    cases owedFrom OwedState.empty l with
    | none => rfl
    | some st => simp only [Option.bind_some, owedFrom, howed st]
  have hprs_eq : pendingReports (l ++ ev' :: ext) = pendingReports ((l ++ [ev]) ++ ext) := by
    have : l ++ ev' :: ext = l ++ [ev'] ++ ext := by simp
    rw [this]; unfold pendingReports
    rw [pendingReportsFrom_append, pendingReportsFrom_append,
        pendingReportsFrom_append, pendingReportsFrom_append]
    cases pendingReportsFrom [] l with
    | none => rfl
    | some prs => simp only [Option.bind_some, pendingReportsFrom, hrep prs]
  refine ⟨ev' :: ext, ?_, ?_, ?_, by rw [howed_eq]; exact howed_fin,
    by rw [hprs_eq]; exact hprs_fin, ?_⟩
  · intro e he
    rcases List.mem_cons.1 he with rfl | hmem
    · exact hown'
    · exact hex_own e hmem
  · intro e he t0 ht0
    rcases List.mem_cons.1 he with rfl | hmem
    · change e.time = some t0 at ht0
      rw [ht'] at ht0; obtain rfl := Option.some.inj ht0; exact hle
    · exact le_trans hle (hlat ▸ hex_from e hmem t0 ht0)
  · refine ⟨cs, by rw [hhost_eq]; exact hR, ?_, ?_⟩
    · intro nm hnm c hc i j r hij hri hna hge
      rw [hhost_eq] at hnm
      exact (hack nm hnm c hc i j r hij hri hna hge).imp id (fun h => (hdef_iff nm r).2 h)
    · intro nm hnm
      rw [hhost_eq] at hnm
      have hmap : ∀ xs : List (Inc Msg),
          IncLive (IncFinishedCalls (tcpLocalConfigOf receiveBytes) key 0 tcpEndpointConfig ((l ++ [ev]) ++ ext) nm) xs →
          IncLive (IncFinishedCalls (tcpLocalConfigOf receiveBytes) key 0 tcpEndpointConfig (l ++ ev' :: ext) nm) xs := by
        intro xs
        induction xs with
        | nil => intro _; trivial
        | cons c rest ih =>
          rintro ⟨hc, hrest⟩
          refine ⟨fun hns => ?_, ih hrest⟩
          obtain ⟨net, hnet, hunt, ha, ho, hp, hfa, htw, hnp, hcl, hab, hrt, hact⟩ := hc hns
          exact ⟨net, hnet, hunt,
            fun i j r hij hri hna hge => (ha i j r hij hri hna hge).imp id (fun h => (hdef_iff nm r).2 h),
            ho, hp,
            fun i r hri hna => (hfa i r hri hna).imp
              (fun ⟨k, tx, hik, hk, htm, hacks⟩ => ⟨k, tx, hik, hk, htm.imp id (fun h => (hdef_iff nm r).2 h), hacks⟩)
              (fun ⟨k, e, hik, hk, htm, hend⟩ => ⟨k, e, hik, hk, htm.imp id (fun h => (hdef_iff nm r).2 h), hend⟩),
            htw, hnp, hcl, hab, hrt, hact⟩
      exact hmap _ (hlive nm hnm)
  · have hnd' : NonDecreasing (l ++ ev :: ext) := by simpa [List.append_assoc] using hnd_fin
    refine ⟨nonDecreasing_swap_same_time (ht.trans ht'.symm) hnd', ?_, ?_⟩
    · have prefixSafe : UnmatchedIcmpOk (tcpLocalConfigOf receiveBytes) key 0 tcpEndpointConfig l := by
        intro i t feedback atEvent protocol pair quote reading reads
        have before := (List.getElem?_eq_some_iff.mp atEvent).1
        have history : (l ++ [ev] ++ ext).take i = l.take i := by
          rw [List.append_assoc, List.take_append_of_le_length (Nat.le_of_lt before)]
        have safeAt := icmp_fin i t feedback (by
          rwa [List.getElem?_append_left (by simp; omega), List.getElem?_append_left before])
          protocol pair quote reading
        rw [history] at safeAt
        exact safeAt reads
      apply unmatchedIcmpOk_append prefixSafe
      intro e mem t feedback he
      have owned : (tcpHostForm receiveBytes key).Own e := by
        rcases List.mem_cons.mp mem with rfl | tail
        · exact hown'
        · exact hex_own e tail
      subst e
      cases owned.1
    · simpa only [HostChallengeThrottleOk, hhost_eq] using challenge_fin

private theorem rowsInv_same_host_same_rows {M Bf Rn Rw Ow Ls : Type}
    {mem : memory.Memory M Bf Rn Rw Ow Ls} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s s' : Tcp M Bf Rn Rw Ow Ls} {cs : Nat → List (Inc Msg)} {l es : List (CallsEv Msg)}
    (hrows_eq : s'.rows = s.rows)
    (hsame : toHostLog (l ++ es) = toHostLog l)
    (hrec_back : (tcpHostForm config.receive_bytes key).Recoverable (l ++ es)
      ((tcpHostForm config.receive_bytes key).latest (l ++ es)) →
      (tcpHostForm config.receive_bytes key).Recoverable l
        ((tcpHostForm config.receive_bytes key).latest l))
    (hRows : RowsInv mem laws config key s cs l) :
    RowsInv mem laws config key s' cs (l ++ es) := by
  have hslot_iff : ∀ i row, SlotSome mem s' i row ↔ SlotSome mem s i row := fun i row => by
    unfold SlotSome; rw [hrows_eq]
  refine
    { count_ok := by rw [hrows_eq]; exact hRows.count_ok
      gen_mono := fun i row g hs hg => by
        rw [hslot_iff] at hs; rw [hsame] at hg; exact hRows.gen_mono i row g hs hg
      cold_mask_sound := fun i row hs => hRows.cold_mask_sound i row ((hslot_iff i row).1 hs)
      live_no_reset := fun i row hs => hRows.live_no_reset i row ((hslot_iff i row).1 hs)
      live_no_close_report := fun i row hs => hRows.live_no_close_report i row ((hslot_iff i row).1 hs)
      est_fin_none := fun i row hs => hRows.est_fin_none i row ((hslot_iff i row).1 hs)
      est_recv_fin := fun i row hs => hRows.est_recv_fin i row ((hslot_iff i row).1 hs)
      rx_shift_eq := fun i row hs => hRows.rx_shift_eq i row ((hslot_iff i row).1 hs)
      retrans_limits_wf := fun i row hs => hRows.retrans_limits_wf i row ((hslot_iff i row).1 hs)
      syn_una_iss_sync := fun i row hs hft => hRows.syn_una_iss_sync i row ((hslot_iff i row).1 hs) hft
      ts_offset_sync := fun i row hs hft => hRows.ts_offset_sync i row ((hslot_iff i row).1 hs) hft
      receive_shift_sync := fun i row hs hft => hRows.receive_shift_sync i row ((hslot_iff i row).1 hs) hft
      pre_sync_clean := fun i row hs => hRows.pre_sync_clean i row ((hslot_iff i row).1 hs)
      send_max_le_buf := fun i row hs => hRows.send_max_le_buf i row ((hslot_iff i row).1 hs)
      reopen_no_syn_data := fun nm hnm => by rw [hsame] at hnm; exact hRows.reopen_no_syn_data nm hnm
      listen_start_clean := fun nm hnm => by rw [hsame] at hnm; exact hRows.listen_start_clean nm hnm
      all_syns_ws := fun nm hnm => by rw [hsame] at hnm; exact hRows.all_syns_ws nm hnm
      slot_wf := fun i row hs => by
        have hli := (hRows.slot_wf i row ((hslot_iff i row).1 hs)).listener
        have hft := (hRows.slot_wf i row ((hslot_iff i row).1 hs)).connected
        refine { (hRows.slot_wf i row ((hslot_iff i row).1 hs)) with
            listener := fun hl => ?_
            connected := fun hf => ?_ }
        · obtain ⟨a, inc, b, hm, c⟩ := hli hl
          exact ⟨a, inc, b, rmi_same_host _ _ hsame hm, c⟩
        · obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18,
            a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29, inc, b, hm, c⟩ := hft hf
          exact ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18,
            a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29, inc, b, rmi_same_host _ _ hsame hm, c⟩
      closed_inc_ended := fun nm hnm inc hinc hno => by
        rw [hsame] at hnm
        obtain ⟨he1, he2, he3⟩ := hRows.closed_inc_ended nm hnm inc hinc (fun ⟨i, row, hs, hst, hid, hm⟩ =>
          hno ⟨i, row, (hslot_iff i row).2 hs, hst, hid, rmi_same_host _ _ hsame hm⟩)
        exact ⟨he1, he2, fun hrec' =>
          let ⟨ha, hf⟩ := he3 (hrec_back hrec')
          ⟨TcpLayerTopRecoverable.ackDeadlinesOkCalls_append_right ha,
           TcpLayerTopRecoverable.finishedAckOkCalls_append_right hf⟩⟩
      unique_tcb := fun i j r1 r2 hij hs1 hs2 =>
        hRows.unique_tcb i j r1 r2 hij ((hslot_iff i r1).1 hs1) ((hslot_iff j r2).1 hs2)
      unique_listen := fun i j r1 r2 hij hs1 hs2 =>
        hRows.unique_listen i j r1 r2 hij ((hslot_iff i r1).1 hs1) ((hslot_iff j r2).1 hs2)
      reopen_saved_sync := fun i row inc ha htw =>
        hRows.reopen_saved_sync i row inc
          ⟨(hslot_iff i row).1 ha.1, ha.2.1, ha.2.2.1, rmi_same_host _ _ hsame.symm ha.2.2.2⟩ htw }

private theorem notBeforeInv_same_host_same_rows {M Bf Rn Rw Ow Ls : Type}
    {mem : memory.Memory M Bf Rn Rw Ow Ls} {laws : TcpStorageLaws mem}
    {s s' : Tcp M Bf Rn Rw Ow Ls} {cs : Nat → List (Inc Msg)} {l l' : List (CallsEv Msg)}
    (hrows_eq : s'.rows = s.rows)
    (hclk_le : s.clock.val ≤ s'.clock.val)
    (hsame : toHostLog l' = toHostLog l)
    (hnb : NotBeforeInv mem laws s cs l) :
    NotBeforeInv mem laws s' cs l' := by
  have hslot_iff : ∀ i row, SlotSome mem s' i row ↔ SlotSome mem s i row := fun i row => by
    unfold SlotSome; rw [hrows_eq]
  have hact_back : ∀ i row inc, ActiveRowInc mem laws s' cs l' i row inc →
      ActiveRowInc mem laws s cs l i row inc := fun i row inc ha =>
    ⟨(hslot_iff i row).1 ha.1, ha.2.1, ha.2.2.1, rmi_same_host _ _ hsame.symm ha.2.2.2⟩
  exact
    { rto_floor := fun i row inc ha => hnb.rto_floor i row inc (hact_back i row inc ha)
      persist_floor := fun i row inc ha => hnb.persist_floor i row inc (hact_back i row inc ha)
      persist_at_una := fun i row inc ha =>
        (hnb.persist_at_una i row inc (hact_back i row inc ha)).clock_mono hclk_le
      time_wait_exact := fun i row inc ha => hnb.time_wait_exact i row inc (hact_back i row inc ha)
      time_wait_only := fun i row hs => hnb.time_wait_only i row ((hslot_iff i row).1 hs)
      user_timeout_valid := fun i row hs => hnb.user_timeout_valid i row ((hslot_iff i row).1 hs)
      idle_positive_and_eligible := fun i row hs =>
        hnb.idle_positive_and_eligible i row ((hslot_iff i row).1 hs)
      idle_deadlines_exact := fun i row hs =>
        hnb.idle_deadlines_exact i row ((hslot_iff i row).1 hs)
      rtt_min_floor := fun i row hs =>
        hnb.rtt_min_floor i row ((hslot_iff i row).1 hs)
      timers_wake_eq := fun i row hs => hnb.timers_wake_eq i row ((hslot_iff i row).1 hs) }

private theorem dueInv_same_host_same_rows {M Bf Rn Rw Ow Ls : Type}
    {mem : memory.Memory M Bf Rn Rw Ow Ls} {laws : TcpStorageLaws mem}
    {s s' : Tcp M Bf Rn Rw Ow Ls} {cs : Nat → List (Inc Msg)} {l es : List (CallsEv Msg)}
    (hrows_eq : s'.rows = s.rows)
    (hclk_le : s.clock.val ≤ s'.clock.val)
    (hrep_eq : s'.reports_owed = s.reports_owed)
    (hsame : toHostLog (l ++ es) = toHostLog l)
    (hdue : DueInv mem laws s cs l) :
    DueInv mem laws s' cs (l ++ es) := by
  have hslot_iff : ∀ i row, SlotSome mem s' i row ↔ SlotSome mem s i row := fun i row => by
    unfold SlotSome; rw [hrows_eq]
  have hact_back : ∀ i row inc, ActiveRowInc mem laws s' cs (l ++ es) i row inc →
      ActiveRowInc mem laws s cs l i row inc := fun i row inc ha =>
    ⟨(hslot_iff i row).1 ha.1, ha.2.1, ha.2.2.1, rmi_same_host _ _ hsame.symm ha.2.2.2⟩
  exact
    { owed_conn_replies := fun i row inc ha => hdue.owed_conn_replies i row inc (hact_back i row inc ha)
      active_open_syn_due := fun i row inc ha hss hnx =>
        (hdue.active_open_syn_due i row inc (hact_back i row inc ha) hss hnx).imp id
          (fun h => ⟨h.1, h.2.imp id (fun hfar => by omega)⟩)
      ack_deadline_armed := fun i row inc idx rx ha hrx hneed hnot => by
        obtain ⟨h1, h2, h3, hr⟩ := hdue.ack_deadline_armed i row inc idx rx (hact_back i row inc ha) hrx hneed hnot
        refine ⟨h1, h2, h3, ?_⟩
        rcases hr with ha1 | ⟨hb1, hb2, hdef | hclk⟩ | hc1
        · exact Or.inl ha1
        · exact Or.inr (Or.inl ⟨hb1, hb2, Or.inl (ackDeferredBelow_append_right hdef)⟩)
        · exact Or.inr (Or.inl ⟨hb1, hb2, Or.inr (by omega)⟩)
        · exact Or.inr (Or.inr hc1)
      unacked_rto_armed := fun i row inc t0 ha ht0 => by
        obtain ⟨hlt, hr⟩ := hdue.unacked_rto_armed i row inc t0 (hact_back i row inc ha) ht0
        exact ⟨hlt, hr.imp id (fun h => h.imp id (fun bound => bound.clock_mono hclk_le))⟩
      unacked_retransmit_armed := fun i row inc ha hlt =>
        (hdue.unacked_retransmit_armed i row inc (hact_back i row inc ha) hlt).imp id
          (fun h => h.imp (fun bound => bound.clock_mono hclk_le) id)
      zwp_armed := fun i row inc bb ha hpw hlen => by
        obtain ⟨hz1, hz2⟩ := hdue.zwp_armed i row inc bb (hact_back i row inc ha) hpw hlen
        exact ⟨fun he => (hz1 he).imp id (fun h => h.imp id (fun hz3 => hz3.imp id (fun bound => bound.clock_mono hclk_le))),
               fun hl => (hz2 hl).imp id (fun h => h.imp id (fun bound => bound.clock_mono hclk_le))⟩
      fin_queued_progress := fun i row inc ha hfin =>
        (hdue.fin_queued_progress i row inc (hact_back i row inc ha) hfin).imp id
          (fun h => h.imp id (fun h2 => h2.imp id (fun hfar => by omega)))
      fin_queued_ready := fun i row inc ha => hdue.fin_queued_ready i row inc (hact_back i row inc ha)
      unsent_progress := fun i row inc ha hft hns hbuf huna =>
        (hdue.unsent_progress i row inc (hact_back i row inc ha) hft hns hbuf huna).imp id
          (fun h => h.imp id (fun hfar => by omega))
      pending_reset_tracked := fun i row hs => hdue.pending_reset_tracked i row ((hslot_iff i row).1 hs)
      pending_report_pullable := fun i row inc ha hnp => by
        rw [hrep_eq]; exact hdue.pending_report_pullable i row inc (hact_back i row inc ha) hnp }

end Helpers

/-! ## `Tcp.step_clock` preserves `TcpTopRel` -/

section StepClock

variable {M Bf Rn Rw Ow Ls : Type} {mem : memory.Memory M Bf Rn Rw Ow Ls}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

theorem step_clock_rel_with_reads {s : Tcp M Bf Rn Rw Ow Ls} {l : List (CallsEv Msg)} {h : List LayerEv}
    {cs : Nat → List (Inc Msg)}
    (now : U64) (hRel : TcpTopRel mem laws config key s l h)
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hRows : RowsInv mem laws config key s cs l)
    (hnb : NotBeforeInv mem laws s cs l) (hdue : DueInv mem laws s cs l) :
    let es : List (CallsEv Msg) := if now > s.clock then [.clockTick now.val] else []
    Tcp.step_clock mem s now = ok (effNow s now, stepped s now) ∧
    (stepped s now).rows = s.rows ∧
    (stepped s now).clock = effNow s now ∧
    (effNow s now).val = (tcpHostForm config.receive_bytes key).clock l now ∧
    TcpTopRel mem laws config key (stepped s now) (l ++ es) h ∧
    HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog (l ++ es)) cs ∧
    RowsInv mem laws config key (stepped s now) cs (l ++ es) ∧
    NotBeforeInv mem laws (stepped s now) cs (l ++ es) ∧
    DueInv mem laws (stepped s now) cs (l ++ es) ∧
    (tcpHostForm config.receive_bytes key).At ((tcpHostForm config.receive_bytes key).clock l now) es ∧
    OnTime (tcpHostForm config.receive_bytes key) l es
      ((tcpHostForm config.receive_bytes key).clock l now)
      ((tcpHostForm config.receive_bytes key).clock l now) := by
  dsimp only
  refine ⟨step_clock_eq mem s now, (by unfold stepped; split <;> rfl),
    stepped_clock s now, effNow_eq_clock now hRel.clock_inv, ?_⟩
  by_cases hgt : now > s.clock
  · have hgtv : s.clock.val < now.val := hgt
    have hstep : stepped s now = { s with clock := now } := by unfold stepped; simp [hgt]
    simp only [hgt, ↓reduceIte]
    rw [hstep]
    have hci := hRel.clock_inv
    have hq := hRel.host_queue
    have hsame : toHostLog (l ++ [.clockTick now.val]) = toHostLog l := by
      rw [toHostLog_append]; simp [toHostLog]
    have hnd : NonDecreasing (l ++ [.clockTick now.val]) :=
      nonDecreasing_append_singleton hci.non_decreasing
        (fun e he ta hta => le_trans (calls_time_le_clock hci e he ta hta) (Nat.le_of_lt hgtv)) rfl
    obtain ⟨ost, host, host_rest⟩ := hq.owed_match
    have host' : owedState (l ++ [.clockTick now.val]) = some ost := by
      unfold owedState at host ⊢; rw [owedFrom_append, host]; rfl
    obtain ⟨prs, hprs, hprs_rest⟩ := hq.pending_reports_match
    have hprs' : pendingReports (l ++ [.clockTick now.val]) = some prs := by
      unfold pendingReports at hprs ⊢; rw [pendingReportsFrom_append, hprs]; rfl
    have hKept' : Kept (tcpHostForm config.receive_bytes key) tcpReading (l ++ [.clockTick now.val]) h :=
      kept_append_same_host_silent hRel.kept (by simp [toHostLog]) rfl rfl rfl rfl
        ⟨ost, host'⟩ ⟨prs, hprs'⟩ hnd
    have hClk' : ClockInv mem laws config.receive_bytes key { s with clock := now } (l ++ [.clockTick now.val]) :=
      { key_eq := hci.key_eq
        non_decreasing := hnd
        clock_eq := by
          change now.val = (tcpHostForm config.receive_bytes key).latest (l ++ [.clockTick now.val])
          rw [latest_append, latest_singleton _ _ now.val rfl, ← hci.clock_eq]
          omega
        host_time_le := fun e he ta hta => by
          rw [hsame] at he; exact le_trans (hci.host_time_le e he ta hta) (Nat.le_of_lt hgtv)
        owed_cap_pos := hci.owed_cap_pos
        owed_cap_ok := hci.owed_cap_ok
        owed_len_le := hci.owed_len_le
        owed_start_lt := hci.owed_start_lt
        turn_bound := hci.turn_bound
        deferred_clock := fun hne => le_trans (hci.deferred_clock hne) (Nat.le_of_lt hgtv)
        row_now_le := fun i row hs => le_trans (hci.row_now_le i row hs) (Nat.le_of_lt hgtv)
        row_ecn_hold_clock := fun i row hs =>
          (hci.row_ecn_hold_clock i row hs).clock_mono (Nat.le_of_lt hgtv)
        row_fresh_isn := fun i row hs =>
          (hci.row_fresh_isn i row hs).clock_mono (Nat.le_of_lt hgtv) }
    have hQ' : HostQueueInv mem laws { s with clock := now } (l ++ [.clockTick now.val]) :=
      { owed_match := ⟨ost, host', host_rest⟩
        deferred_rows_sync := hq.deferred_rows_sync
        deferred_row_logged := fun i row hs hst hbit =>
          List.mem_append_left _ (hq.deferred_row_logged i row hs hst hbit)
        deferred_tw_live := fun i row hs hst hbit =>
          (hq.deferred_tw_live i row hs hst hbit)
        deferred_owed_imp := hq.deferred_owed_imp
        deferred_mask_bits := hq.deferred_mask_bits
        deferred_at_far := hq.deferred_at_far
        reports_owed_sound := hq.reports_owed_sound
        advice_owed_sound := hq.advice_owed_sound
        pending_reports_match := ⟨prs, hprs', hprs_rest⟩ }
    have hR' : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig
        (toHostLog (l ++ [.clockTick now.val])) cs := by rw [hsame]; exact hR
    have hRows' := rowsInv_same_host_same_rows (s := s) (s' := { s with clock := now })
      rfl hsame
      (recoverable_back_of_own ⟨rfl, rfl⟩ rfl (by rw [← hci.clock_eq]; exact Nat.le_of_lt hgtv))
      hRows
    have hnb' := notBeforeInv_same_host_same_rows (s := s) (s' := { s with clock := now })
      rfl (Nat.le_of_lt hgtv) hsame hnb
    have hdue' := dueInv_same_host_same_rows (s := s) (s' := { s with clock := now }) rfl
      (Nat.le_of_lt hgtv) rfl hsame hdue
    have hclk_eq : (tcpHostForm config.receive_bytes key).clock l now = now.val := by
      change max now.val ((tcpHostForm config.receive_bytes key).latest l) = now.val
      rw [← hci.clock_eq]; omega
    have hAt : (tcpHostForm config.receive_bytes key).At
        ((tcpHostForm config.receive_bytes key).clock l now) [.clockTick now.val] := by
      intro e he t' ht'
      simp only [List.mem_singleton] at he; subst he
      rw [hclk_eq]; exact (Option.some.inj ht').symm
    have hOnTime : OnTime (tcpHostForm config.receive_bytes key) l [.clockTick now.val]
        ((tcpHostForm config.receive_bytes key).clock l now)
        ((tcpHostForm config.receive_bytes key).clock l now) := by
      rw [hclk_eq]
      exact onTime_of_rel_same_host hci hClk' hQ' hR hRows hRows' hsame
        (Nat.le_of_lt hgtv) (le_refl now.val) hKept'.allowed.2.2.2.2.1
    exact ⟨⟨hKept', hClk', hQ', ⟨cs, hR', hRows', hnb', hdue'⟩,
    hsame.symm ▸ hRel.no_wire_close, hsame.symm ▸ hRel.no_rtt_cleared,
    hsame.symm ▸ hRel.open_first⟩, hR', hRows', hnb', hdue', hAt, hOnTime⟩
  · have hstep : stepped s now = s := by unfold stepped; simp [hgt]
    simp only [hgt, ↓reduceIte, List.append_nil]
    rw [hstep]
    exact ⟨hRel, hR, hRows, hnb, hdue, (fun _ hm => by cases hm), fun hrec => by rw [List.append_nil]; exact hrec⟩

theorem step_clock_rel {s : Tcp M Bf Rn Rw Ow Ls} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (hRel : TcpTopRel mem laws config key s l h) :
    let es : List (CallsEv Msg) := if now > s.clock then [.clockTick now.val] else []
    TcpTopRel mem laws config key (stepped s now) (l ++ es) h ∧
    (tcpHostForm config.receive_bytes key).At ((tcpHostForm config.receive_bytes key).clock l now) es ∧
    OnTime (tcpHostForm config.receive_bytes key) l es
      ((tcpHostForm config.receive_bytes key).clock l now)
      ((tcpHostForm config.receive_bytes key).clock l now) := by
  dsimp only
  obtain ⟨cs, hR, hRows, hnb, hdue⟩ := hRel.witness
  obtain ⟨_, _, _, _, hRel', _, _, _, _, hAt, hOnTime⟩ :=
    step_clock_rel_with_reads now hRel hR hRows hnb hdue
  exact ⟨hRel', hAt, hOnTime⟩

end StepClock

/-! ## `Layer.deferred` on `Prepared.Reset` and `Prepared.Row` -/

section Deferred

variable {M Bf Rn Rw Ow Ls : Type} {mem : memory.Memory M Bf Rn Rw Ow Ls}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

private theorem bv8_or_and_right (a b c : BitVec 8) : ((a ||| b) &&& c) = ((a &&& c) ||| (b &&& c)) := by
  apply BitVec.eq_of_getElem_eq
  intro i hi
  simp only [BitVec.getElem_and, BitVec.getElem_or]
  cases a[i] <;> cases b[i] <;> cases c[i] <;> rfl

private theorem deferred_mask_bits_or_owed (m : U8)
    (h : (m &&& ~~~(DEFERRED_ROWS ||| DEFERRED_OWED)) = 0#u8) :
    ((m ||| DEFERRED_OWED) &&& ~~~(DEFERRED_ROWS ||| DEFERRED_OWED)) = 0#u8 := by
  apply UScalar.eq_of_val_eq
  have h1 : (DEFERRED_OWED &&& ~~~(DEFERRED_ROWS ||| DEFERRED_OWED)).bv = 0#8 := by
    unfold DEFERRED_ROWS DEFERRED_OWED; decide
  have hbv : ((m ||| DEFERRED_OWED) &&& ~~~(DEFERRED_ROWS ||| DEFERRED_OWED)).bv = 0#8 := by
    rw [UScalar.bv_and, UScalar.bv_or, bv8_or_and_right]
    have hm : (m &&& ~~~(DEFERRED_ROWS ||| DEFERRED_OWED)).bv = 0#8 := by rw [h]; rfl
    rw [← UScalar.bv_and, hm, ← UScalar.bv_and, h1]; simp
  exact congrArg BitVec.toNat hbv

private theorem deferred_mask_bits_or_rows (m : U8)
    (h : (m &&& ~~~(DEFERRED_ROWS ||| DEFERRED_OWED)) = 0#u8) :
    ((m ||| DEFERRED_ROWS) &&& ~~~(DEFERRED_ROWS ||| DEFERRED_OWED)) = 0#u8 := by
  apply UScalar.eq_of_val_eq
  have h1 : (DEFERRED_ROWS &&& ~~~(DEFERRED_ROWS ||| DEFERRED_OWED)).bv = 0#8 := by
    unfold DEFERRED_ROWS DEFERRED_OWED; decide
  have hbv : ((m ||| DEFERRED_ROWS) &&& ~~~(DEFERRED_ROWS ||| DEFERRED_OWED)).bv = 0#8 := by
    rw [UScalar.bv_and, UScalar.bv_or, bv8_or_and_right]
    have hm : (m &&& ~~~(DEFERRED_ROWS ||| DEFERRED_OWED)).bv = 0#8 := by rw [h]; rfl
    rw [← UScalar.bv_and, hm, ← UScalar.bv_and, h1]; simp
  exact congrArg BitVec.toNat hbv

private theorem bv8_or_self_and (a b : BitVec 8) : ((a ||| b) &&& b) = b := by
  apply BitVec.eq_of_getElem_eq
  intro i hi
  simp only [BitVec.getElem_and, BitVec.getElem_or]
  cases a[i] <;> cases b[i] <;> rfl

private theorem or_deferred_owed_ne_zero (m : U8) : (m ||| DEFERRED_OWED) ≠ 0#u8 := by
  intro h0
  have hbv : ((m ||| DEFERRED_OWED) &&& DEFERRED_OWED).bv = DEFERRED_OWED.bv := by
    rw [UScalar.bv_and, UScalar.bv_or, bv8_or_self_and]
  rw [h0] at hbv
  have hne : (0#u8 &&& DEFERRED_OWED).bv ≠ DEFERRED_OWED.bv := by
    unfold DEFERRED_OWED; decide
  exact hne hbv

private theorem or_deferred_rows_ne_zero (m : U8) : (m ||| DEFERRED_ROWS) ≠ 0#u8 := by
  intro h0
  have hbv : ((m ||| DEFERRED_ROWS) &&& DEFERRED_ROWS).bv = DEFERRED_ROWS.bv := by
    rw [UScalar.bv_and, UScalar.bv_or, bv8_or_self_and]
  rw [h0] at hbv
  have hne : (0#u8 &&& DEFERRED_ROWS).bv ≠ DEFERRED_ROWS.bv := by
    unfold DEFERRED_ROWS; decide
  exact hne hbv

private theorem or_deferred_rows_and_rows_ne_zero (m : U8) :
    ((m ||| DEFERRED_ROWS) &&& DEFERRED_ROWS) ≠ 0#u8 := by
  intro h0
  have hbv : ((m ||| DEFERRED_ROWS) &&& DEFERRED_ROWS).bv = DEFERRED_ROWS.bv := by
    rw [UScalar.bv_and, UScalar.bv_or, bv8_or_self_and]
  rw [h0] at hbv
  have hne : (0#u8 : U8).bv ≠ DEFERRED_ROWS.bv := by unfold DEFERRED_ROWS; decide
  exact hne hbv

private theorem or_deferred_owed_and_rows_ne_of (m : U8)
    (h : (m &&& DEFERRED_ROWS) ≠ 0#u8) :
    ((m ||| DEFERRED_OWED) &&& DEFERRED_ROWS) ≠ 0#u8 := by
  intro h0
  apply h
  apply UScalar.eq_of_val_eq
  have hdisj : (DEFERRED_OWED &&& DEFERRED_ROWS).bv = 0#8 := by
    unfold DEFERRED_OWED DEFERRED_ROWS; decide
  have hbv : (m &&& DEFERRED_ROWS).bv = ((m ||| DEFERRED_OWED) &&& DEFERRED_ROWS).bv := by
    symm
    rw [UScalar.bv_and, UScalar.bv_or, bv8_or_and_right, ← UScalar.bv_and,
      ← UScalar.bv_and, hdisj]
    simp
  rw [h0] at hbv
  exact congrArg BitVec.toNat hbv

private theorem or_deferred_rows_and_owed_eq (m : U8) :
    ((m ||| DEFERRED_ROWS) &&& DEFERRED_OWED) = (m &&& DEFERRED_OWED) := by
  apply UScalar.eq_of_val_eq
  have hdisj : (DEFERRED_ROWS &&& DEFERRED_OWED).bv = 0#8 := by
    unfold DEFERRED_ROWS DEFERRED_OWED; decide
  have hbv : ((m ||| DEFERRED_ROWS) &&& DEFERRED_OWED).bv = (m &&& DEFERRED_OWED).bv := by
    rw [UScalar.bv_and, UScalar.bv_or, bv8_or_and_right, ← UScalar.bv_and,
      ← UScalar.bv_and, hdisj]
    simp
  exact congrArg BitVec.toNat hbv

private theorem deferRow_cold_bit (c : U8) :
    ((c ||| conn.COLD_DEFERRED).val &&& conn.COLD_DEFERRED.val) ≠ 0 := by
  rw [← UScalar.val_and]
  have hbv : ((c ||| conn.COLD_DEFERRED) &&& conn.COLD_DEFERRED).bv = conn.COLD_DEFERRED.bv := by
    rw [UScalar.bv_and, UScalar.bv_or, bv8_or_self_and]
  have hv : ((c ||| conn.COLD_DEFERRED) &&& conn.COLD_DEFERRED).val = conn.COLD_DEFERRED.val :=
    congrArg BitVec.toNat hbv
  rw [hv]
  unfold conn.COLD_DEFERRED; decide

private theorem deferRow_cold_mask_sound {Bf Rn : Type} (r : conn.Conn Bf Rn)
    (h : ColdMaskSound r) : ColdMaskSound (deferRow r) := by
  have htx_eq : ((r.cold_mask ||| conn.COLD_DEFERRED).val &&& conn.COLD_TX.val) =
      (r.cold_mask.val &&& conn.COLD_TX.val) := by
    rw [← UScalar.val_and, ← UScalar.val_and]
    have hd : (conn.COLD_DEFERRED &&& conn.COLD_TX).bv = 0#8 := by
      unfold conn.COLD_DEFERRED conn.COLD_TX; decide
    have hbv : ((r.cold_mask ||| conn.COLD_DEFERRED) &&& conn.COLD_TX).bv =
        (r.cold_mask &&& conn.COLD_TX).bv := by
      rw [UScalar.bv_and, UScalar.bv_or, bv8_or_and_right, ← UScalar.bv_and,
        ← UScalar.bv_and, hd]; simp
    exact congrArg BitVec.toNat hbv
  have hrx_eq : ((r.cold_mask ||| conn.COLD_DEFERRED).val &&& conn.COLD_RX.val) =
      (r.cold_mask.val &&& conn.COLD_RX.val) := by
    rw [← UScalar.val_and, ← UScalar.val_and]
    have hd : (conn.COLD_DEFERRED &&& conn.COLD_RX).bv = 0#8 := by
      unfold conn.COLD_DEFERRED conn.COLD_RX; decide
    have hbv : ((r.cold_mask ||| conn.COLD_DEFERRED) &&& conn.COLD_RX).bv =
        (r.cold_mask &&& conn.COLD_RX).bv := by
      rw [UScalar.bv_and, UScalar.bv_or, bv8_or_and_right, ← UScalar.bv_and,
        ← UScalar.bv_and, hd]; simp
    exact congrArg BitVec.toNat hbv
  exact ⟨fun ht => by change ((r.cold_mask ||| conn.COLD_DEFERRED).val &&& conn.COLD_TX.val) ≠ 0
                      rw [htx_eq]; exact h.1 ht,
         fun hr => by change ((r.cold_mask ||| conn.COLD_DEFERRED).val &&& conn.COLD_RX.val) ≠ 0
                      rw [hrx_eq]; exact h.2 hr⟩

/-- `Layer.deferred` when `s.prepared = Prepared.Reset` and `0 < s.owed_len.val`.
Requires `s.deferred_mask ≠ 0#u8 → s.deferred_at = effNow s now` (maintained by
`Tcp.choose_len`, which calls `clear_deferred` whenever `effNow > s.deferred_at`). -/
theorem deferred_reset_rel {s : Tcp M Bf Rn Rw Ow Ls} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64)
    (hRel : TcpTopRel mem laws config key s l h)
    (hp : s.prepared = Prepared.Reset)
    (howed_pos : 0 < s.owed_len.val)
    (hdef_at : s.deferred_mask ≠ 0#u8 → s.deferred_at = effNow s now) :
    ∃ s'' es, (tcpTakes mem).LayerInst.deferred s now = ok s'' ∧
      TcpTopRel mem laws config key s'' (l ++ es) h ∧
      (tcpHostForm config.receive_bytes key).At ((tcpHostForm config.receive_bytes key).clock l now) es ∧
      OnTime (tcpHostForm config.receive_bytes key) l es
        ((tcpHostForm config.receive_bytes key).clock l now)
        ((tcpHostForm config.receive_bytes key).clock l now) := by
  obtain ⟨hRel1, hAt, hOn⟩ := step_clock_rel (mem := mem) (laws := laws) (config := config) (key := key) now hRel
  set es : List (CallsEv Msg) := if now > s.clock then [.clockTick now.val] else []
  let s1 := stepped s now
  let s'' : Tcp M Bf Rn Rw Ow Ls :=
    { s1 with
      prepared := Prepared.Nothing,
      deferred_mask := s.deferred_mask ||| DEFERRED_OWED,
      deferred_at := effNow s now }
  have hdef_eq : (tcpTakes mem).LayerInst.deferred s now = ok s'' :=
    deferred_chosen_reset mem s now hp
  refine ⟨s'', es, hdef_eq, ?_, hAt, hOn⟩
  obtain ⟨cs, hR1, hRows1, hnb1, hdue1⟩ := hRel1.witness
  have hci1 := hRel1.clock_inv
  have hq1 := hRel1.host_queue
  have hs1_rows : s1.rows = s.rows := by unfold s1 stepped; split <;> rfl
  have hs1_dm : s1.deferred_mask = s.deferred_mask := by unfold s1 stepped; split <;> rfl
  have hs1_da : s1.deferred_at = s.deferred_at := by unfold s1 stepped; split <;> rfl
  have hs1_ol : s1.owed_len = s.owed_len := by unfold s1 stepped; split <;> rfl
  have hs1_clk : s1.clock = effNow s now := stepped_clock s now
  have hRel'' : TcpTopRel mem laws config key s'' (l ++ es) h :=
    { kept := hRel1.kept
      clock_inv :=
        { key_eq := hci1.key_eq
          non_decreasing := hci1.non_decreasing
          clock_eq := hci1.clock_eq
          host_time_le := hci1.host_time_le
          owed_cap_pos := hci1.owed_cap_pos
          owed_cap_ok := hci1.owed_cap_ok
          owed_len_le := hci1.owed_len_le
          owed_start_lt := hci1.owed_start_lt
          turn_bound := hci1.turn_bound
          deferred_clock := fun _ => by change (effNow s now).val ≤ s1.clock.val; rw [hs1_clk]
          row_now_le := hci1.row_now_le
          row_ecn_hold_clock := hci1.row_ecn_hold_clock
          row_fresh_isn := hci1.row_fresh_isn }
      host_queue :=
        { owed_match := hq1.owed_match
          deferred_rows_sync := fun hex => by
            have h1 := hq1.deferred_rows_sync hex
            rw [hs1_dm] at h1
            exact or_deferred_owed_and_rows_ne_of s.deferred_mask h1
          deferred_row_logged := fun i row hs hst hbit => by
            have h1 := hq1.deferred_rows_sync ⟨i, row, hs, hst, hbit⟩
            rw [hs1_dm] at h1
            have hdm_ne : s.deferred_mask ≠ 0#u8 := fun h0 => by
              apply h1; rw [h0]
              apply UScalar.eq_of_val_eq; rw [UScalar.val_and]; simp
            have hlog := hq1.deferred_row_logged i row hs hst hbit
            rw [hs1_da, hdef_at hdm_ne] at hlog
            exact hlog
          deferred_tw_live := fun i row hs hst hbit => by
            have h1 := hq1.deferred_rows_sync ⟨i, row, hs, hst, hbit⟩
            rw [hs1_dm] at h1
            have hdm_ne : s.deferred_mask ≠ 0#u8 := fun h0 => by
              apply h1; rw [h0]
              apply UScalar.eq_of_val_eq; rw [UScalar.val_and]; simp
            have hlog := hq1.deferred_tw_live i row hs hst hbit
            rw [hs1_da, hdef_at hdm_ne] at hlog
            exact hlog
          deferred_owed_imp := fun _ => by change 0 < s1.owed_len.val; rw [hs1_ol]; exact howed_pos
          deferred_mask_bits := deferred_mask_bits_or_owed s.deferred_mask
            (by rw [← hs1_dm]; exact hq1.deferred_mask_bits)
          deferred_at_far := fun h0 => absurd h0 (or_deferred_owed_ne_zero s.deferred_mask)
          reports_owed_sound := hq1.reports_owed_sound
          advice_owed_sound := hq1.advice_owed_sound
          pending_reports_match := hq1.pending_reports_match }
      witness := ⟨cs, hR1,
        by
          have h := rowsInv_same_host_same_rows (s := s1) (s' := s'') (l := l ++ es) (es := [])
            rfl (by simp) (by intro hr; simpa using hr) hRows1
          simpa using h,
        notBeforeInv_same_host_same_rows (s := s1) (s' := s'') rfl (le_refl _) rfl hnb1,
        by
          have h := dueInv_same_host_same_rows (s := s1) (s' := s'') (l := l ++ es) (es := [])
            rfl (le_refl _) rfl (by simp) hdue1
          simpa using h⟩
      no_wire_close := hRel1.no_wire_close
      no_rtt_cleared := hRel1.no_rtt_cleared
      open_first := hRel1.open_first }
  exact hRel''

/-- Starting an empty-flight retransmission timer preserves the current incarnation history. -/
private theorem rowMatches_first_arm {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (old : RowMatchesInc lwB lwE l nm row inc)
    (empty : row.send.una = row.send.max)
    (notTw : row.state ≠ .TimeWait) (now probe deadline wake : U64)
    (kept : row.ecn.timer_hold = true → deadline.val = seq.FAR.val) :
    RowMatchesInc lwB lwE l nm { row with incarnation := { row.incarnation with
      retrans := { row.incarnation.retrans with
        retry_since := now
        probe_since := probe
        r1_advised := false
        retransmissions := 0#u8
        first_handoff := .Deferred }
      timers := { row.incarnation.timers with retransmit := deadline, wake := wake } } } inc := by
  have noFlight : ¬ row.send.una.val < row.send.max.val := by
    rw [empty]
    exact Nat.lt_irrefl _
  refine { old with
    ecn_sync := ?_
    retrans_sync := fun _ flight => (noFlight flight).elim
    retrans_timer_ge_lastSend := fun _ _ flight => (noFlight flight).elim
    tw_retransmit_clear := fun tw => (notTw tw).elim }
  intro tuple
  obtain ⟨ever, mark, req, echo, cwr, cwrBack, reduced, delayed, window⟩ := old.ecn_sync tuple
  refine ⟨ever, mark, req, echo, cwr, cwrBack, reduced, ?_, window⟩
  intro live
  dsimp only
  intro i x m read process ece eligible window c current below noTimer
  have held := (delayed live i x m read process ece eligible window c current below noTimer).1
  refine ⟨held, ?_⟩
  rw [kept held]
  exact min_le_right _ _

/-- Lower deferral at the selected row's prepare clock. The first unsent
segment can arm its retransmission timer without altering the protocol log. -/
theorem deferred_row_rel {s : Tcp M Bf Rn Rw Ow Ls} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (at_ : Usize) (row : conn.Conn Bf Rn)
    (hRel : TcpTopRel mem laws config key s l h)
    (hp : s.prepared = Prepared.Row at_)
    (hslot : SlotSome mem s at_ row)
    (hlive : row.state ≠ .Closed)
    (preparedClock : (effNow s now).val ≤ row.now.val)
    (hdef_at : s.deferred_mask ≠ 0#u8 → s.deferred_at = effNow s now)
    (hdtw : TcpLayerTopInv.DeferredTwLive (effNow s now) row) :
    ∃ s'' es, (tcpTakes mem).LayerInst.deferred s now = ok s'' ∧
      TcpTopRel mem laws config key s'' (l ++ es) h ∧
      (tcpHostForm config.receive_bytes key).At ((tcpHostForm config.receive_bytes key).clock l now) es ∧
      OnTime (tcpHostForm config.receive_bytes key) l es
        ((tcpHostForm config.receive_bytes key).clock l now)
        ((tcpHostForm config.receive_bytes key).clock l now) ∧
      es = [.deferred (effNow s now).val (slotRecordId at_ row)] ∧
      s''.clock = effNow s now ∧
      ∃ armed,
        output.Conn.arm_deferred_first mem.coreconvertAsRefSelf_BufferSliceU8Inst
          mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
          mem.coreconvertAsMutSelf_RunsSliceRunInst row s.built.plan (effNow s now) = ok armed ∧
        SlotSome mem s'' at_ (deferRow armed) := by
  obtain ⟨cs, hR, hRows, hnb, hdue⟩ := hRel.witness
  have hci := hRel.clock_inv
  have hq := hRel.host_queue
  obtain ⟨n, hn, _⟩ := hRows.count_ok
  obtain ⟨n_at, hcnt_at, hlt_at, hrow_at⟩ := hslot
  rw [hn] at hcnt_at
  obtain rfl := ok_inj hcnt_at
  have hat_lt : at_.val < n.val := hlt_at
  obtain ⟨armed, arm, armFields⟩ := TcpLayerTopTimersChosen.arm_deferred_first_fields
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
    row s.built.plan (effNow s now)
  obtain ⟨t', turn', hdef_eq, hcnt', hturn_lt, hread'⟩ :=
    deferred_chosen_row mem laws.rows s now at_ row armed n hp hn hat_lt hrow_at arm
  have armListen (listen : row.state = .Listen) : armed = row := by
    have returned := arm
    rw [TcpLayerTopTimersChosen.arm_deferred_first_spec] at returned
    simp only [TcpLayerTopTimersChosen.canArmDeferredFirst, listen, Bool.and_false, Bool.false_and,
      Bool.false_eq_true, ↓reduceIte] at returned
    exact (ok_inj returned).symm
  have armTw (tw : row.state = .TimeWait) : armed = row := by
    have returned := arm
    rw [TcpLayerTopTimersChosen.arm_deferred_first_spec] at returned
    simp only [TcpLayerTopTimersChosen.canArmDeferredFirst, tw, Bool.and_false, Bool.false_and,
      Bool.false_eq_true, ↓reduceIte] at returned
    exact (ok_inj returned).symm
  let marked := deferRow armed
  have frame : marked = { (deferRow row) with
      incarnation.retrans := armed.incarnation.retrans, incarnation.timers := armed.incarnation.timers } := by
    rcases armFields with rfl | ⟨_, _, _, _, rfl, _, _⟩ <;> rfl
  have advice : armed.incarnation.retrans.negative_advice_owed = row.incarnation.retrans.negative_advice_owed := by
    rcases armFields with rfl | ⟨_, _, _, _, rfl, _, _⟩ <;> rfl
  have synR2 : armed.incarnation.retrans.r2_syn_ms = row.incarnation.retrans.r2_syn_ms := by
    rcases armFields with rfl | ⟨_, _, _, _, rfl, _, _⟩ <;> rfl
  have persist : armed.incarnation.timers.persist = row.incarnation.timers.persist := by
    rcases armFields with rfl | ⟨_, _, _, _, rfl, _, _⟩ <;> rfl
  have timeWait : armed.incarnation.timers.time_wait = row.incarnation.timers.time_wait := by
    rcases armFields with rfl | ⟨_, _, _, _, rfl, _, _⟩ <;> rfl
  have idle : armed.incarnation.timers.idle = row.incarnation.timers.idle := by
    rcases armFields with rfl | ⟨_, _, _, _, rfl, _, _⟩ <;> rfl
  have ack : armed.incarnation.timers.ack = row.incarnation.timers.ack := by
    rcases armFields with rfl | ⟨_, _, _, _, rfl, _, _⟩ <;> rfl
  have markedMatch {inc : Inc Msg} (log : List (CallsEv Msg)) (nm : Nat)
      (old : RowMatchesInc (bufLaw laws) (runsLaw laws) log nm row inc) :
      RowMatchesInc (bufLaw laws) (runsLaw laws) log nm marked inc := by
    have matched : RowMatchesInc (bufLaw laws) (runsLaw laws) log nm armed inc := by
      rcases armFields with rfl | ⟨empty, stopped, deadline, wake, rfl, clock, _⟩
      · exact old
      · by_cases tw : row.state = .TimeWait
        · rw [armTw tw]; exact old
        · apply rowMatches_first_arm old empty tw _ _ deadline wake
          intro held
          simpa only [held, ↓reduceIte, stopped] using clock
    exact (rmi_with _ _ _ _ _ _ _ _).2 matched
  let s1 := stepped s now
  let s'' : Tcp M Bf Rn Rw Ow Ls :=
    { s1 with
      rows := t', turn := turn', prepared := Prepared.Nothing,
      deferred_mask := s.deferred_mask ||| DEFERRED_ROWS,
      deferred_at := effNow s now }
  let nm := slotRecordId at_ row
  let ev : CallsEv Msg := .deferred (effNow s now).val nm
  have hs1_clk : s1.clock = effNow s now := stepped_clock s now
  have hclk_le : s.clock.val ≤ (effNow s now).val := by rw [effNow_val]; exact Nat.le_max_right _ _
  have hsame : toHostLog (l ++ [ev]) = toHostLog l := by rw [toHostLog_append]; simp [toHostLog, ev]
  have hnd : NonDecreasing (l ++ [ev]) :=
    nonDecreasing_append_singleton hci.non_decreasing
      (fun e he ta hta => le_trans (calls_time_le_clock hci e he ta hta) hclk_le) rfl
  obtain ⟨ost, host, host_rest⟩ := hq.owed_match
  have host' : owedState (l ++ [ev]) = some ost := by
    unfold owedState at host ⊢; rw [owedFrom_append, host]; rfl
  obtain ⟨prs, hprs, hprs_rest⟩ := hq.pending_reports_match
  have hprs' : pendingReports (l ++ [ev]) = some prs := by
    unfold pendingReports at hprs ⊢; rw [pendingReportsFrom_append, hprs]; rfl
  have hKept' : Kept (tcpHostForm config.receive_bytes key) tcpReading (l ++ [ev]) h :=
    kept_append_same_host_silent hRel.kept (by simp [toHostLog, ev]) rfl rfl rfl rfl
      ⟨ost, host'⟩ ⟨prs, hprs'⟩ hnd
  have hslot_iff : ∀ j r', SlotSome mem s'' j r' ↔
      (j = at_ ∧ r' = marked) ∨ (j ≠ at_ ∧ SlotSome mem s j r') := by
    intro j r'
    unfold SlotSome
    constructor
    · rintro ⟨n', hn', hjlt, hr'⟩
      change mem.fictionet_corelayerRowsSelf_RowsConnInst.count t' = ok n' at hn'
      rw [hcnt'] at hn'; obtain rfl := ok_inj hn'
      change mem.fictionet_corelayerRowsSelf_RowsConnInst.row t' j = ok (some r') at hr'
      rw [hread' j] at hr'
      by_cases hj : j = at_
      · subst hj; simp only [↓reduceIte] at hr'
        exact Or.inl ⟨rfl, (Option.some.inj (ok_inj hr')).symm⟩
      · simp only [hj, ↓reduceIte] at hr'
        exact Or.inr ⟨hj, n, hn, hjlt, hr'⟩
    · rintro (⟨rfl, rfl⟩ | ⟨hne, n', hn', hjlt, hr'⟩)
      · refine ⟨n, hcnt', hat_lt, ?_⟩
        change mem.fictionet_corelayerRowsSelf_RowsConnInst.row t' j = ok (some marked)
        rw [hread' j]; simp [marked]
      · rw [hn] at hn'; obtain rfl := ok_inj hn'
        refine ⟨n, hcnt', hjlt, ?_⟩
        change mem.fictionet_corelayerRowsSelf_RowsConnInst.row t' j = ok (some r')
        rw [hread' j]; simp [hne, hr']
  have hslot_back : ∀ j r', SlotSome mem s'' j r' →
      ∃ r0, SlotSome mem s j r0 ∧
        (r0 = r' ∨ (j = at_ ∧ r0 = row ∧ r' = marked)) := by
    intro j r' hs
    rcases (hslot_iff j r').1 hs with ⟨rfl, rfl⟩ | ⟨_, hs0⟩
    · exact ⟨row, ⟨n, hn, hat_lt, hrow_at⟩, Or.inr ⟨rfl, rfl, rfl⟩⟩
    · exact ⟨r', hs0, Or.inl rfl⟩
  have lookupFields {j : Usize} {original current : conn.Conn Bf Rn}
      (relation : original = current ∨ (j = at_ ∧ original = row ∧ current = marked)) :
      current.state = original.state ∧ current.ends = original.ends ∧ current.bound = original.bound := by
    rcases relation with same | ⟨_, source, target⟩
    · subst current
      exact ⟨rfl, rfl, rfl⟩
    · subst original current
      rw [frame]
      exact ⟨rfl, rfl, rfl⟩
  have selectedAt (j : Usize) (r0 : conn.Conn Bf Rn)
      (slot : SlotSome mem s j r0) (selected : j = at_) : r0 = row := by
    subst j
    obtain ⟨_, _, _, read⟩ := slot
    exact Option.some.inj (ok_inj (read.symm.trans hrow_at))
  have hslot_fwd : ∀ j r0, SlotSome mem s j r0 →
      SlotSome mem s'' j (if j = at_ then marked else r0) := by
    intro j r0 hs0
    by_cases hj : j = at_
    · subst hj
      obtain ⟨_, _, _, hr0⟩ := hs0
      have hreq : r0 = row := Option.some.inj (ok_inj (hr0.symm.trans hrow_at))
      subst hreq
      simp only [↓reduceIte]
      exact (hslot_iff j marked).2 (Or.inl ⟨rfl, rfl⟩)
    · simp only [hj, ↓reduceIte]
      exact (hslot_iff j r0).2 (Or.inr ⟨hj, hs0⟩)
  have hClk' : ClockInv mem laws config.receive_bytes key s'' (l ++ [ev]) :=
    { key_eq := by change s1.key = key; unfold s1 stepped; split <;> exact hci.key_eq
      non_decreasing := hnd
      clock_eq := by
        change s1.clock.val = (tcpHostForm config.receive_bytes key).latest (l ++ [ev])
        rw [hs1_clk, latest_append, latest_singleton _ _ (effNow s now).val rfl, ← hci.clock_eq]
        omega
      host_time_le := fun e he ta hta => by
        rw [hsame] at he
        change ta ≤ s1.clock.val; rw [hs1_clk]
        exact le_trans (hci.host_time_le e he ta hta) hclk_le
      owed_cap_pos := by change 0 < ((owedLaw laws).view s1.owed).length; unfold s1 stepped; split <;> exact hci.owed_cap_pos
      owed_cap_ok := by change ((owedLaw laws).view s1.owed).length ≤ _; unfold s1 stepped; split <;> exact hci.owed_cap_ok
      owed_len_le := by change s1.owed_len.val ≤ ((owedLaw laws).view s1.owed).length; unfold s1 stepped; split <;> exact hci.owed_len_le
      owed_start_lt := by change s1.owed_start.val < ((owedLaw laws).view s1.owed).length; unfold s1 stepped; split <;> exact hci.owed_start_lt
      turn_bound := fun n' hn' _ => by
        change mem.fictionet_corelayerRowsSelf_RowsConnInst.count t' = ok n' at hn'
        rw [hcnt'] at hn'; obtain rfl := ok_inj hn'; exact hturn_lt
      deferred_clock := fun _ => by change (effNow s now).val ≤ s1.clock.val; rw [hs1_clk]
      row_now_le := fun j r' hs => by
        obtain ⟨r0, hs0, hrel0⟩ := hslot_back j r' hs
        change r'.now.val ≤ s1.clock.val; rw [hs1_clk]
        rcases hrel0 with rfl | ⟨_, rfl, rfl⟩ <;>
          simpa only [frame, deferRow, conn.Conn.retrans, conn.Conn.timers] using le_trans (hci.row_now_le j r0 hs0) hclk_le
      row_ecn_hold_clock := fun j r' hs => by
        obtain ⟨r0, hs0, slot⟩ := hslot_back j r' hs
        have old := hci.row_ecn_hold_clock j r0 hs0
        change EcnHoldClock r' s1.clock
        rw [hs1_clk]
        rcases slot with rfl | ⟨_, rfl, rfl⟩
        · exact old.clock_mono hclk_le
        · rcases armFields with same | ⟨_, stopped, _, _, shape, _, _⟩
          · simpa only [marked, same, deferRow, EcnHoldClock] using old.clock_mono hclk_le
          · intro four live held _
            have oldFour : HasFourTuple r0.state := by simpa only [marked, shape, deferRow] using four
            have oldLive : r0.state ≠ .TimeWait := by simpa only [marked, shape, deferRow] using live
            have oldHeld : r0.ecn.timer_hold = true := by simpa only [marked, shape, deferRow] using held
            exact (old oldFour oldLive oldHeld stopped).trans hclk_le
      row_fresh_isn := fun j r' hs => by
        obtain ⟨r0, hs0, slot⟩ := hslot_back j r' hs
        have old := hci.row_fresh_isn j r0 hs0
        change FreshIsnClock _ r' s1.clock
        rw [hs1_clk]
        rcases slot with rfl | ⟨_, rfl, rfl⟩
        · exact old.clock_mono hclk_le
        · rw [frame]
          exact old.of_frame id rfl rfl rfl rfl rfl hclk_le }
  have hs1_ol : s1.owed_len = s.owed_len := by unfold s1 stepped; split <;> rfl
  have hs1_os : s1.owed_start = s.owed_start := by unfold s1 stepped; split <;> rfl
  have hs1_ow : s1.owed = s.owed := by unfold s1 stepped; split <;> rfl
  have hs1_ro : s1.reports_owed = s.reports_owed := by unfold s1 stepped; split <;> rfl
  have hs1_ao : s1.advice_owed = s.advice_owed := by unfold s1 stepped; split <;> rfl
  have hQ' : HostQueueInv mem laws s'' (l ++ [ev]) :=
    { owed_match := by
        obtain ⟨h1, h2, h3, h4, h5⟩ := host_rest
        refine ⟨ost, host', by change ost.replies.length = s1.owed_len.val; rw [hs1_ol]; exact h1,
          fun k hk => by
            change k < s1.owed_len.val at hk; rw [hs1_ol] at hk
            change ∃ item entry, ((owedLaw laws).view s1.owed).val[(s1.owed_start.val + k) % ((owedLaw laws).view s1.owed).length]? = _ ∧ _
            rw [hs1_ow, hs1_os]; exact h2 k hk,
          h3,
          fun nm' entry hmem => by
            obtain ⟨j, r0, ends, sq, tos, hop, ts_p, ts_v, ts_e, hs0, hid, hrs, hm⟩ := h4 nm' entry hmem
            refine ⟨j, if j = at_ then marked else r0, ends, sq, tos, hop, ts_p, ts_v, ts_e,
              hslot_fwd j r0 hs0, ?_, ?_, hm⟩
            · split
              · rename_i hit
                have same := selectedAt j r0 hs0 hit
                subst r0
                simpa only [frame, deferRow, conn.Conn.retrans, conn.Conn.timers, slotRecordId] using hid
              · exact hid
            · split
              · rename_i hit
                have same := selectedAt j r0 hs0 hit
                subst r0
                simpa only [frame, deferRow, conn.Conn.retrans, conn.Conn.timers] using hrs
              · exact hrs,
          fun j r' ends sq tos hop ts_p ts_v ts_e hs' hrs => by
            obtain ⟨r0, hs0, hrel0⟩ := hslot_back j r' hs'
            rcases hrel0 with rfl | ⟨_, rfl, rfl⟩
            · exact h5 j r0 ends sq tos hop ts_p ts_v ts_e hs0 hrs
            · simpa only [frame, deferRow, conn.Conn.retrans, conn.Conn.timers, slotRecordId] using
                h5 j r0 ends sq tos hop ts_p ts_v ts_e hs0 (by simpa only [frame, deferRow, conn.Conn.retrans, conn.Conn.timers] using hrs)⟩
      deferred_rows_sync := fun _ => or_deferred_rows_and_rows_ne_zero s.deferred_mask
      deferred_row_logged := fun j r' hs' hst hbit => by
        rcases (hslot_iff j r').1 hs' with ⟨rfl, rfl⟩ | ⟨_, hs0⟩
        · simpa only [frame, deferRow, conn.Conn.retrans, conn.Conn.timers, slotRecordId, s'', ev, nm] using
            List.mem_append_right l (List.mem_singleton_self ev)
        · have h1 := hq.deferred_rows_sync ⟨j, r', hs0, hst, hbit⟩
          have hdm_ne : s.deferred_mask ≠ 0#u8 := fun h0 => by
            apply h1; rw [h0]; apply UScalar.eq_of_val_eq; rw [UScalar.val_and]; simp
          have hlog := hq.deferred_row_logged j r' hs0 hst hbit
          rw [hdef_at hdm_ne] at hlog
          exact List.mem_append_left _ hlog
      deferred_tw_live := fun j r' hs' hst hbit => by
        rcases (hslot_iff j r').1 hs' with ⟨rfl, rfl⟩ | ⟨_, hs0⟩
        · have hk : (deferRow armed).state = row.state ∧
              (deferRow armed).timers.time_wait = row.timers.time_wait ∧
              (deferRow armed).tw_at_far = row.tw_at_far := by
            rcases armFields with rfl | ⟨_, _, _, _, rfl, _, _⟩ <;> exact ⟨rfl, rfl, rfl⟩
          exact TcpLayerTopInv.DeferredTwLive.frame hdtw hk.1 hk.2.1 hk.2.2
        · have h1 := hq.deferred_rows_sync ⟨j, r', hs0, hst, hbit⟩
          have hdm_ne : s.deferred_mask ≠ 0#u8 := fun h0 => by
            apply h1; rw [h0]; apply UScalar.eq_of_val_eq; rw [UScalar.val_and]; simp
          have hlog := hq.deferred_tw_live j r' hs0 hst hbit
          rw [hdef_at hdm_ne] at hlog
          exact hlog
      deferred_owed_imp := fun hne => by
        change ((s.deferred_mask ||| DEFERRED_ROWS) &&& DEFERRED_OWED) ≠ 0#u8 at hne
        rw [or_deferred_rows_and_owed_eq] at hne
        change 0 < s1.owed_len.val; rw [hs1_ol]
        exact hq.deferred_owed_imp hne
      deferred_mask_bits := deferred_mask_bits_or_rows s.deferred_mask hq.deferred_mask_bits
      deferred_at_far := fun h0 => absurd h0 (or_deferred_rows_ne_zero s.deferred_mask)
      reports_owed_sound := fun hr j r' hs' => by
        change s1.reports_owed = false at hr; rw [hs1_ro] at hr
        obtain ⟨r0, hs0, hrel0⟩ := hslot_back j r' hs'
        rcases hrel0 with rfl | ⟨_, rfl, rfl⟩ <;>
          simpa only [frame, deferRow, conn.Conn.retrans, conn.Conn.timers, slotRecordId, advice, synR2, persist, timeWait, idle, ack] using hq.reports_owed_sound hr j r0 hs0
      advice_owed_sound := fun ha j r' hs' => by
        change s1.advice_owed = false at ha; rw [hs1_ao] at ha
        obtain ⟨r0, hs0, hrel0⟩ := hslot_back j r' hs'
        rcases hrel0 with rfl | ⟨_, rfl, rfl⟩ <;>
          simpa only [frame, deferRow, conn.Conn.retrans, conn.Conn.timers, slotRecordId, advice, synR2, persist, timeWait, idle, ack] using hq.advice_owed_sound ha j r0 hs0
      pending_reports_match := by
        obtain ⟨hndp, hp2, hp3⟩ := hprs_rest
        refine ⟨prs, hprs', hndp, fun j r' hs' => by
            obtain ⟨r0, hs0, hrel0⟩ := hslot_back j r' hs'
            rcases hrel0 with rfl | ⟨_, rfl, rfl⟩ <;>
              simpa only [frame, deferRow, conn.Conn.retrans, conn.Conn.timers, slotRecordId, advice, synR2, persist, timeWait, idle, ack, rowPendingReports] using hp2 j r0 hs0,
          fun nm' r => by
            rw [hp3 nm' r]
            constructor
            · rintro ⟨j, r0, hs0, hid, hr⟩
              refine ⟨j, if j = at_ then marked else r0, hslot_fwd j r0 hs0, ?_, ?_⟩
              · split
                · rename_i hit
                  have same := selectedAt j r0 hs0 hit
                  subst r0
                  simpa only [frame, deferRow, conn.Conn.retrans, conn.Conn.timers, slotRecordId] using hid
                · exact hid
              · split
                · rename_i hit
                  have same := selectedAt j r0 hs0 hit
                  subst r0
                  simpa only [frame, deferRow, conn.Conn.retrans, conn.Conn.timers, rowPendingReports] using hr
                · exact hr
            · rintro ⟨j, r', hs', hid, hr⟩
              obtain ⟨r0, hs0, hrel0⟩ := hslot_back j r' hs'
              rcases hrel0 with rfl | ⟨_, rfl, rfl⟩
              · exact ⟨j, r0, hs0, hid, hr⟩
              · exact ⟨j, r0, hs0, by simpa only [frame, deferRow, conn.Conn.retrans, conn.Conn.timers, slotRecordId] using hid,
                  by simpa only [frame, deferRow, conn.Conn.retrans, conn.Conn.timers, rowPendingReports] using hr⟩⟩ }
  have hR' : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig
      (toHostLog (l ++ [ev])) cs := by rw [hsame]; exact hR
  have hact_back : ∀ j r' inc, ActiveRowInc mem laws s'' cs (l ++ [ev]) j r' inc →
      ∃ r0, ActiveRowInc mem laws s cs l j r0 inc ∧
        (r0 = r' ∨ (j = at_ ∧ r0 = row ∧ r' = marked)) := by
    intro j r' inc ⟨hs', hst, hlast, hm⟩
    obtain ⟨r0, hs0, hrel0⟩ := hslot_back j r' hs'
    rcases hrel0 with rfl | ⟨rfl, rfl, rfl⟩
    · exact ⟨r0, ⟨hs0, hst, hlast, rmi_same_host _ _ hsame.symm hm⟩, Or.inl rfl⟩
    · have live : r0.state ≠ .Closed := by simpa only [frame, deferRow, conn.Conn.retrans, conn.Conn.timers] using hst
      have last : (cs (slotRecordId j r0)).getLast? = some inc := by
        simpa only [frame, deferRow, conn.Conn.retrans, conn.Conn.timers, slotRecordId] using hlast
      have listening := (hRows.slot_wf j r0 hs0).listener
      have tuple := (hRows.slot_wf j r0 hs0).connected
      have oldMatch : RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId j r0) r0 inc := by
        by_cases isListen : r0.state = .Listen
        · obtain ⟨_, oldInc, oldLast, read, _⟩ := listening isListen
          rw [last] at oldLast
          obtain rfl := Option.some.inj oldLast
          exact read
        · have isTuple : HasFourTuple r0.state := by
            cases state : r0.state <;> simp [HasFourTuple, state] at live isListen ⊢
          obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
            oldInc, oldLast, read, _⟩ := tuple isTuple
          rw [last] at oldLast
          obtain rfl := Option.some.inj oldLast
          exact read
      exact ⟨r0, ⟨hs0, live, last, oldMatch⟩, Or.inr ⟨rfl, rfl, rfl⟩⟩
  have hRows' : RowsInv mem laws config key s'' cs (l ++ [ev]) :=
    { count_ok := by obtain ⟨n0, hn0, hcfg⟩ := hRows.count_ok; rw [hn] at hn0; obtain rfl := ok_inj hn0; exact ⟨n, hcnt', hcfg⟩
      gen_mono := fun j r' g hs' hg => by
        rw [hsame] at hg
        obtain ⟨r0, hs0, hrel0⟩ := hslot_back j r' hs'
        rcases hrel0 with rfl | ⟨_, rfl, rfl⟩ <;>
          simpa only [frame, deferRow, conn.Conn.retrans, conn.Conn.timers, slotRecordId, advice, synR2, persist, timeWait, idle, ack] using hRows.gen_mono j r0 g hs0 hg
      cold_mask_sound := fun j r' hs' => by
        obtain ⟨r0, hs0, hrel0⟩ := hslot_back j r' hs'
        rcases hrel0 with rfl | ⟨_, rfl, rfl⟩
        · exact hRows.cold_mask_sound j r0 hs0
        · apply deferRow_cold_mask_sound
          have old := hRows.cold_mask_sound j r0 hs0
          rcases armFields with rfl | ⟨_, _, _, _, rfl, _, _⟩
          · exact old
          · refine ⟨old.1, ?_⟩
            intro active
            apply old.2
            simp only [coldRx, Bool.or_eq_true, Bool.false_eq_true] at active ⊢
            clear * - active
            tauto
      live_no_reset := fun j r' hs' hne => by
        obtain ⟨r0, hs0, hrel0⟩ := hslot_back j r' hs'
        rcases hrel0 with rfl | ⟨_, rfl, rfl⟩
        · exact hRows.live_no_reset j r0 hs0 hne
        · simp only [frame, deferRow, conn.Conn.retrans, conn.Conn.timers, slotRecordId, advice, synR2, persist, timeWait, idle, ack] at hne ⊢
          exact hRows.live_no_reset j r0 hs0 hne
      live_no_close_report := fun j r' hs' hne => by
        obtain ⟨r0, hs0, hrel0⟩ := hslot_back j r' hs'
        rcases hrel0 with rfl | ⟨_, rfl, rfl⟩
        · exact hRows.live_no_close_report j r0 hs0 hne
        · simp only [frame, deferRow, conn.Conn.retrans, conn.Conn.timers, slotRecordId, advice, synR2, persist, timeWait, idle, ack] at hne ⊢
          exact hRows.live_no_close_report j r0 hs0 hne
      est_fin_none := fun j r' hs' => by
        obtain ⟨r0, hs0, hrel0⟩ := hslot_back j r' hs'
        rcases hrel0 with rfl | ⟨_, rfl, rfl⟩ <;>
          simpa only [frame, deferRow, conn.Conn.retrans, conn.Conn.timers, slotRecordId, advice, synR2, persist, timeWait, idle, ack] using hRows.est_fin_none j r0 hs0
      est_recv_fin := fun j r' hs' => by
        obtain ⟨r0, hs0, hrel0⟩ := hslot_back j r' hs'
        rcases hrel0 with rfl | ⟨_, rfl, rfl⟩ <;>
          simpa only [frame, deferRow, conn.Conn.retrans, conn.Conn.timers, slotRecordId, advice, synR2, persist, timeWait, idle, ack] using hRows.est_recv_fin j r0 hs0
      rx_shift_eq := fun j r' hs' => by
        obtain ⟨r0, hs0, hrel0⟩ := hslot_back j r' hs'
        rcases hrel0 with rfl | ⟨_, rfl, rfl⟩ <;>
          simpa only [frame, deferRow, conn.Conn.retrans, conn.Conn.timers, slotRecordId, advice, synR2, persist, timeWait, idle, ack] using hRows.rx_shift_eq j r0 hs0
      retrans_limits_wf := fun j r' hs' => by
        obtain ⟨r0, hs0, hrel0⟩ := hslot_back j r' hs'
        rcases hrel0 with rfl | ⟨_, rfl, rfl⟩ <;>
          simpa only [frame, deferRow, conn.Conn.retrans, conn.Conn.timers, slotRecordId, advice, synR2, persist, timeWait, idle, ack] using hRows.retrans_limits_wf j r0 hs0
      syn_una_iss_sync := fun j r' hs' hft => by
        obtain ⟨r0, hs0, hrel0⟩ := hslot_back j r' hs'
        rcases hrel0 with rfl | ⟨_, rfl, rfl⟩
        · exact hRows.syn_una_iss_sync j r0 hs0 hft
        · simp only [frame, deferRow, conn.Conn.retrans, conn.Conn.timers, slotRecordId, advice, synR2, persist, timeWait, idle, ack] at hft ⊢
          exact hRows.syn_una_iss_sync j r0 hs0 hft
      ts_offset_sync := fun j r' hs' hft => by
        obtain ⟨r0, hs0, hrel0⟩ := hslot_back j r' hs'
        rcases hrel0 with rfl | ⟨_, rfl, rfl⟩
        · exact hRows.ts_offset_sync j r0 hs0 hft
        · simp only [frame, deferRow, conn.Conn.retrans, conn.Conn.timers, slotRecordId, advice, synR2, persist, timeWait, idle, ack] at hft ⊢
          exact hRows.ts_offset_sync j r0 hs0 hft
      receive_shift_sync := fun j r' hs' hft => by
        obtain ⟨r0, hs0, hrel0⟩ := hslot_back j r' hs'
        rcases hrel0 with rfl | ⟨_, rfl, rfl⟩
        · exact hRows.receive_shift_sync j r0 hs0 hft
        · simp only [frame, deferRow, conn.Conn.retrans, conn.Conn.timers, slotRecordId, advice, synR2, persist, timeWait, idle, ack] at hft ⊢
          exact hRows.receive_shift_sync j r0 hs0 hft
      pre_sync_clean := fun j r' hs' => by
        obtain ⟨r0, hs0, hrel0⟩ := hslot_back j r' hs'
        rcases hrel0 with rfl | ⟨_, rfl, rfl⟩ <;>
          simpa only [frame, deferRow, conn.Conn.retrans, conn.Conn.timers, slotRecordId, advice, synR2, persist, timeWait, idle, ack] using hRows.pre_sync_clean j r0 hs0
      send_max_le_buf := fun j r' hs' hft => by
        obtain ⟨r0, hs0, hrel0⟩ := hslot_back j r' hs'
        rcases hrel0 with rfl | ⟨_, rfl, rfl⟩
        · exact hRows.send_max_le_buf j r0 hs0 hft
        · simp only [frame, deferRow, conn.Conn.retrans, conn.Conn.timers, slotRecordId, advice, synR2, persist, timeWait, idle, ack] at hft ⊢
          exact hRows.send_max_le_buf j r0 hs0 hft
      reopen_no_syn_data := fun nm' hnm' => by rw [hsame] at hnm'; exact hRows.reopen_no_syn_data nm' hnm'
      listen_start_clean := fun nm' hnm' => by rw [hsame] at hnm'; exact hRows.listen_start_clean nm' hnm'
      all_syns_ws := fun nm' hnm' => by rw [hsame] at hnm'; exact hRows.all_syns_ws nm' hnm'
      slot_wf := fun j r' hs' => by
        obtain ⟨r0, hs0, hrel0⟩ := hslot_back j r' hs'
        have h1 := (hRows.slot_wf j r0 hs0).recv_ring
        have h2 := (hRows.slot_wf j r0 hs0).send_ring
        have h3 := (hRows.slot_wf j r0 hs0).recv_storage
        have h4 := (hRows.slot_wf j r0 hs0).send_storage
        have h5 := (hRows.slot_wf j r0 hs0).early_rows
        have h6 := (hRows.slot_wf j r0 hs0).sacked_rows
        have h7 := (hRows.slot_wf j r0 hs0).sack_board
        have h8 := (hRows.slot_wf j r0 hs0).early_runs
        have h9 := (hRows.slot_wf j r0 hs0).ack_delay_le
        have h10 := (hRows.slot_wf j r0 hs0).challenge_le
        have h11 := (hRows.slot_wf j r0 hs0).keep_alive_ms_ok
        have h12 := (hRows.slot_wf j r0 hs0).user_timeout_ms_ok
        have h13 := (hRows.slot_wf j r0 hs0).idle_off_iff
        have hcl := (hRows.slot_wf j r0 hs0).closed
        have hli := (hRows.slot_wf j r0 hs0).listener
        have hft := (hRows.slot_wf j r0 hs0).connected
        rcases hrel0 with rfl | ⟨_, rfl, rfl⟩
        · refine { (hRows.slot_wf j r0 hs0) with
            listener := fun hl => ?_
            connected := fun hf => ?_ }
          · obtain ⟨a, inc, b, hm, c⟩ := hli hl; exact ⟨a, inc, b, rmi_same_host _ _ hsame hm, c⟩
          · obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18,
              a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29, inc, b, hm, c⟩ := hft hf
            exact ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18,
              a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29, inc, b, rmi_same_host _ _ hsame hm, c⟩
        · simp only [frame, deferRow, conn.Conn.retrans, conn.Conn.timers, slotRecordId]
          refine { (hRows.slot_wf j r0 hs0) with
              closed := fun hc => absurd hc hlive
              listener := fun hl => ?_
              connected := fun hf => ?_ }
          · obtain ⟨a, inc, b, hm, c⟩ := hli hl
            refine ⟨by rw [armListen hl]; exact a, inc, b, ?_, c⟩
            simpa only [frame, deferRow, conn.Conn.retrans, conn.Conn.timers, slotRecordId] using markedMatch _ _ (rmi_same_host _ _ hsame hm)
          · obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18,
              a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29, inc, b, hm, c⟩ := hft hf
            have unaClock : armed.retrans.una_since.val ≤ r0.now.val := by
              rcases armFields with rfl | ⟨_, _, _, _, rfl, _, _⟩
              · exact a22
              · exact a22
            have probeClock : armed.retrans.probe_since = seq.FAR ∨
                armed.retrans.probe_since.val ≤ r0.now.val := by
              rcases armFields with rfl | ⟨_, _, _, _, rfl, _, _⟩
              · exact a29
              · dsimp only
                split
                · split
                  · exact Or.inr preparedClock
                  · exact a29
                · exact a29
            exact ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18,
              a19, a20, a21, unaClock, a23, a24, a25, a26, a27, a28, probeClock, inc, b, by
                simpa only [frame, deferRow, conn.Conn.retrans, conn.Conn.timers, slotRecordId] using markedMatch _ _ (rmi_same_host _ _ hsame hm), c⟩
      closed_inc_ended := fun nm' hnm' inc hinc hno => by
        rw [hsame] at hnm'
        obtain ⟨he1, he2, he3⟩ := hRows.closed_inc_ended nm' hnm' inc hinc (fun ⟨j, r0, hs0, hst, hid, hm⟩ => by
          apply hno
          refine ⟨j, if j = at_ then marked else r0, hslot_fwd j r0 hs0, ?_, ?_, ?_⟩
          · split
            · rename_i hit
              have same := selectedAt j r0 hs0 hit
              subst r0
              simpa only [frame, deferRow, conn.Conn.retrans, conn.Conn.timers] using hst
            · exact hst
          · split
            · rename_i hit
              have same := selectedAt j r0 hs0 hit
              subst r0
              simpa only [frame, deferRow, conn.Conn.retrans, conn.Conn.timers, slotRecordId] using hid
            · exact hid
          · split
            · rename_i hit
              have same := selectedAt j r0 hs0 hit
              subst r0
              exact markedMatch _ _ (rmi_same_host _ _ hsame hm)
            · exact rmi_same_host _ _ hsame hm)
        exact ⟨he1, he2, fun hrec' =>
          let ⟨ha, hf⟩ := he3 (recoverable_back_of_own ⟨rfl, rfl⟩ rfl (by rw [← hci.clock_eq]; exact hclk_le) hrec')
          ⟨TcpLayerTopRecoverable.ackDeadlinesOkCalls_append_right ha,
           TcpLayerTopRecoverable.finishedAckOkCalls_append_right hf⟩⟩
      unique_tcb := fun i j r1 r2 hij hs1 hs2 hf1 hf2 => by
        obtain ⟨r10, hs10, hr1⟩ := hslot_back i r1 hs1
        obtain ⟨r20, hs20, hr2⟩ := hslot_back j r2 hs2
        obtain ⟨state1, ends1, _⟩ := lookupFields hr1
        obtain ⟨state2, ends2, _⟩ := lookupFields hr2
        rw [state1] at hf1
        rw [state2] at hf2
        rw [ends1, ends2]
        exact hRows.unique_tcb i j r10 r20 hij hs10 hs20 hf1 hf2
      unique_listen := fun i j r1 r2 hij hs1 hs2 hl1 hl2 hp' => by
        obtain ⟨r10, hs10, hr1⟩ := hslot_back i r1 hs1
        obtain ⟨r20, hs20, hr2⟩ := hslot_back j r2 hs2
        obtain ⟨state1, ends1, bound1⟩ := lookupFields hr1
        obtain ⟨state2, ends2, bound2⟩ := lookupFields hr2
        rw [state1] at hl1
        rw [state2] at hl2
        rw [ends1, ends2] at hp'
        rw [bound1, bound2]
        exact hRows.unique_listen i j r10 r20 hij hs10 hs20 hl1 hl2 hp'
      reopen_saved_sync := fun j r' inc ha htw => by
        obtain ⟨r0, ha0, hr0⟩ := hact_back j r' inc ha
        rcases hr0 with rfl | ⟨_, rfl, rfl⟩
        · exact hRows.reopen_saved_sync j r0 inc ha0 htw
        · simp only [frame, deferRow, conn.Conn.retrans, conn.Conn.timers, slotRecordId, advice, synR2, persist, timeWait, idle, ack] at htw ⊢
          exact hRows.reopen_saved_sync j r0 inc ha0 htw }
  have hnb' : NotBeforeInv mem laws s'' cs (l ++ [ev]) :=
    { rto_floor := fun j r' inc ha hne => by
        obtain ⟨r0, ha0, hr0⟩ := hact_back j r' inc ha
        rcases hr0 with rfl | ⟨rfl, rfl, rfl⟩
        · exact hnb.rto_floor j r0 inc ha0 hne
        · rcases armFields with same | ⟨_, oldTimer, deadline, _, shape, when, _⟩
          · simpa only [marked, same, deferRow] using
              hnb.rto_floor j r0 inc ha0 (by simpa only [marked, same, deferRow] using hne)
          · rw [frame]
            refine ⟨(effNow s now).val, preparedClock, ?_⟩
            have notListen : r0.state ≠ .Listen := by
              intro listen
              apply hne
              simpa only [marked, armListen listen, deferRow] using oldTimer
            have isTuple : HasFourTuple r0.state := by
              cases state : r0.state <;> simp [HasFourTuple, state] at hlive notListen ⊢
            have tuple := (hRows.slot_wf j r0 ha0.1).connected
            obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, minimum, _⟩ := tuple isTuple
            have bound : min ((effNow s now).val + r0.rtt.rto.val) seq.FAR.val ≤ deadline.val := by
              rw [when]
              split
              · rw [oldTimer]
                exact min_le_right _ _
              · exact le_rfl
            simpa only [shape, deferRow, max_eq_right minimum] using bound
      persist_floor := fun j r' inc ha hne => by
        obtain ⟨r0, ha0, hr0⟩ := hact_back j r' inc ha
        rcases hr0 with rfl | ⟨_, rfl, rfl⟩
        · exact hnb.persist_floor j r0 inc ha0 hne
        · simp only [frame, deferRow, conn.Conn.retrans, conn.Conn.timers, slotRecordId, advice, synR2, persist, timeWait, idle, ack] at hne ⊢
          exact hnb.persist_floor j r0 inc ha0 hne
      persist_at_una := fun j r' inc ha => by
        obtain ⟨r0, ha0, hr0⟩ := hact_back j r' inc ha
        have wake := (hnb.persist_at_una j r0 inc ha0).clock_mono (after := s1.clock)
          (by rw [hs1_clk]; exact hclk_le)
        rcases hr0 with rfl | ⟨_, rfl, rfl⟩ <;>
          simpa only [PersistWake, frame, deferRow, conn.Conn.retrans, conn.Conn.timers, persist] using wake
      time_wait_exact := fun j r' inc ha htw => by
        obtain ⟨r0, ha0, hr0⟩ := hact_back j r' inc ha
        rcases hr0 with rfl | ⟨_, rfl, rfl⟩
        · exact hnb.time_wait_exact j r0 inc ha0 htw
        · simp only [frame, deferRow, conn.Conn.retrans, conn.Conn.timers, slotRecordId, advice, synR2, persist, timeWait, idle, ack] at htw ⊢
          exact hnb.time_wait_exact j r0 inc ha0 htw
      time_wait_only := fun j r' hs' hne => by
        obtain ⟨r0, hs0, hr0⟩ := hslot_back j r' hs'
        rcases hr0 with rfl | ⟨_, rfl, rfl⟩
        · exact hnb.time_wait_only j r0 hs0 hne
        · simp only [frame, deferRow, conn.Conn.retrans, conn.Conn.timers, slotRecordId, advice, synR2, persist, timeWait, idle, ack] at hne ⊢
          exact hnb.time_wait_only j r0 hs0 hne
      user_timeout_valid := fun j r' hs' hcl => by
        obtain ⟨r0, hs0, hr0⟩ := hslot_back j r' hs'
        rcases hr0 with rfl | ⟨_, rfl, rfl⟩
        · exact hnb.user_timeout_valid j r0 hs0 hcl
        · simp only [frame, deferRow, conn.Conn.retrans, conn.Conn.timers, slotRecordId, advice, synR2, persist, timeWait, idle, ack] at hcl ⊢
          exact hnb.user_timeout_valid j r0 hs0 hcl
      idle_positive_and_eligible := fun j r' hs' hne => by
        obtain ⟨r0, hs0, hr0⟩ := hslot_back j r' hs'
        rcases hr0 with rfl | ⟨_, rfl, rfl⟩
        · exact hnb.idle_positive_and_eligible j r0 hs0 hne
        · simp only [frame, deferRow, conn.Conn.retrans, conn.Conn.timers, slotRecordId, advice, synR2, persist, timeWait, idle, ack] at hne ⊢
          exact hnb.idle_positive_and_eligible j r0 hs0 hne
      idle_deadlines_exact := fun j r' hs' => by
        obtain ⟨r0, hs0, hr0⟩ := hslot_back j r' hs'
        rcases hr0 with rfl | ⟨_, rfl, rfl⟩ <;>
          simpa only [KaOwedDue, frame, deferRow, conn.Conn.retrans, conn.Conn.timers, idle, keepAliveDeadline, userTimeoutDeadline] using hnb.idle_deadlines_exact j r0 hs0
      rtt_min_floor := fun j r' hs' => by
        obtain ⟨r0, hs0, hr0⟩ := hslot_back j r' hs'
        rcases hr0 with rfl | ⟨_, rfl, rfl⟩ <;>
          simpa only [frame, deferRow, conn.Conn.retrans, conn.Conn.timers, slotRecordId, advice, synR2, persist, timeWait, idle, ack] using hnb.rtt_min_floor j r0 hs0
      timers_wake_eq := fun j r' hs' => by
        obtain ⟨r0, hs0, hr0⟩ := hslot_back j r' hs'
        rcases hr0 with rfl | ⟨_, rfl, rfl⟩
        · exact hnb.timers_wake_eq j r0 hs0
        · rcases armFields with same | ⟨_, _, _, _, shape, _, settled⟩
          · simpa only [marked, same, deferRow] using hnb.timers_wake_eq j r0 hs0
          · simpa only [frame, shape, deferRow] using settled }
  have hready_defer : ∀ r0 : conn.Conn Bf Rn, RowReadyOrDeferred (deferRow r0) := fun r0 =>
    Or.inr (deferRow_cold_bit r0.cold_mask)
  have hdue' : DueInv mem laws s'' cs (l ++ [ev]) :=
    { owed_conn_replies := fun j r' inc ha hne => by
        obtain ⟨r0, ha0, hr0⟩ := hact_back j r' inc ha
        rcases hr0 with rfl | ⟨_, rfl, rfl⟩
        · exact hdue.owed_conn_replies j r0 inc ha0 hne
        · exact hready_defer armed
      active_open_syn_due := fun j r' inc ha hst hnx => by
        obtain ⟨r0, ha0, hr0⟩ := hact_back j r' inc ha
        rcases hr0 with rfl | ⟨_, rfl, rfl⟩
        · exact (hdue.active_open_syn_due j r0 inc ha0 hst hnx).imp id
            (fun h => ⟨h.1, h.2.imp id (fun hf => by show seq.FAR.val ≤ s1.clock.val + _; rw [hs1_clk]; omega)⟩)
        · exact Or.inl (hready_defer armed)
      ack_deadline_armed := fun j r' inc idx rx ha hrx hneed hnot => by
        obtain ⟨r0, ha0, hr0⟩ := hact_back j r' inc ha
        obtain ⟨h1, h2, h3, hr⟩ := hdue.ack_deadline_armed j r0 inc idx rx ha0 hrx hneed hnot
        rcases hr0 with rfl | ⟨rfl, rfl, rfl⟩
        · refine ⟨h1, h2, h3, ?_⟩
          rcases hr with ha1 | ⟨hb1, hb2, hdef | hclk⟩ | hc1
          · exact Or.inl ha1
          · exact Or.inr (Or.inl ⟨hb1, hb2, Or.inl (ackDeferredBelow_append_right hdef)⟩)
          · exact Or.inr (Or.inl ⟨hb1, hb2, Or.inr (by change rx.t + TcpProtoSpec.ackDelayMs ≤ s1.clock.val; rw [hs1_clk]; omega)⟩)
          · exact Or.inr (Or.inr hc1)
        · simp only [frame, deferRow, conn.Conn.retrans, conn.Conn.timers, slotRecordId, ack]
          refine ⟨h1, h2, h3, ?_⟩
          rcases hr with ⟨hao, _⟩ | ⟨hb1, _, hdef | hclk⟩ | hc1
          · refine Or.inr (Or.inl ⟨hao, deferRow_cold_bit r0.cold_mask, ?_⟩)
            by_cases hlt : (effNow s now).val < rx.t + TcpProtoSpec.ackDelayMs
            · refine Or.inl ⟨(effNow s now).val, ?_, ?_, hlt⟩
              · simpa only [ev, nm, slotRecordId] using List.mem_append_right l (List.mem_singleton_self ev)
              · have hrx_le : rx.t ≤ s.clock.val := by
                  have hmem_proto : TcpProtoSpec.Event.received rx ∈ inc.proto :=
                    List.mem_of_getElem? hrx
                  obtain ⟨ent, hent_mem, hent_eq⟩ := List.mem_filterMap.1 hmem_proto
                  have hent_t : ent.time = rx.t := by
                    cases ent with
                    | received x _ => cases hent_eq; rfl
                    | wire ev => cases ev <;> cases hent_eq; rfl
                    | user _ c => cases c <;> cases hent_eq
                    | _ => cases hent_eq
                  have hle_ent := TcpLayerTopRecoverable.entries_time_le_of_hostReads hR hci.host_time_le
                    ha0.2.2.2.in_names inc (List.mem_of_getLast? ha0.2.2.1) ent hent_mem
                  omega
                exact le_trans hrx_le hclk_le
            · exact Or.inr (by change rx.t + TcpProtoSpec.ackDelayMs ≤ s1.clock.val; rw [hs1_clk]; omega)
          · exact Or.inr (Or.inl ⟨hb1, deferRow_cold_bit r0.cold_mask, Or.inl (ackDeferredBelow_append_right hdef)⟩)
          · exact Or.inr (Or.inl ⟨hb1, deferRow_cold_bit r0.cold_mask,
              Or.inr (by change rx.t + TcpProtoSpec.ackDelayMs ≤ s1.clock.val; rw [hs1_clk]; omega)⟩)
          · exact Or.inr (Or.inr hc1)
      unacked_rto_armed := fun j r' inc t0 ha ht0 => by
        obtain ⟨r0, ha0, hr0⟩ := hact_back j r' inc ha
        obtain ⟨hlt, hr⟩ := hdue.unacked_rto_armed j r0 inc t0 ha0 ht0
        change r'.send.una.val < r'.send.max.val ∧
          (RowReadyOrDeferred r' ∨ r'.timers.retransmit ≠ seq.FAR ∨
            RtoProgressClock r' s1.clock)
        rw [hs1_clk]
        rcases hr0 with rfl | ⟨_, rfl, rfl⟩
        · exact ⟨hlt, hr.imp id (fun h => h.imp id (fun bound => bound.clock_mono hclk_le))⟩
        · exact ⟨by simpa only [frame, deferRow, conn.Conn.retrans, conn.Conn.timers] using hlt, Or.inl (hready_defer armed)⟩
      unacked_retransmit_armed := fun j r' inc ha hlt => by
        obtain ⟨r0, ha0, hr0⟩ := hact_back j r' inc ha
        change r'.timers.retransmit ≠ seq.FAR ∨ RtoProgressClock r' s1.clock ∨
          r'.state = .Listen
        rw [hs1_clk]
        rcases hr0 with rfl | ⟨_, rfl, rfl⟩
        · exact (hdue.unacked_retransmit_armed j r0 inc ha0 hlt).imp id
            (fun h => h.imp (fun bound => bound.clock_mono hclk_le) id)
        · rcases armFields with same | ⟨noFlight, _, _, _, shape, _, _⟩
          · have hlt0 : r0.send.una.val < r0.send.max.val := by
              simpa only [marked, same, deferRow] using hlt
            rcases hdue.unacked_retransmit_armed j r0 inc ha0 hlt0 with h1 | h2 | h4
            · exact Or.inl (by simpa only [marked, same, deferRow] using h1)
            · exact Or.inr (Or.inl (by
                simpa only [marked, same, deferRow, RtoProgressClock] using h2.clock_mono hclk_le))
            · exact Or.inr (Or.inr (by simpa only [marked, same, deferRow] using h4))
          · exact absurd hlt (by
              simp only [marked, shape, deferRow, conn.Conn.send, noFlight, lt_irrefl,
                not_false_eq_true])
      zwp_armed := fun j r' inc bb ha hpw hlen => by
        obtain ⟨r0, ha0, hr0⟩ := hact_back j r' inc ha
        change (r'.send.una = r'.send.next →
            RowReadyOrDeferred r' ∨ r'.timers.persist ≠ seq.FAR ∨
              (r'.send.una.val < r'.send.max.val ∧ r'.timers.retransmit ≠ seq.FAR) ∨
              RtoProgressClock r' s1.clock) ∧
          (r'.send.una.val < r'.send.next.val →
            RowReadyOrDeferred r' ∨ r'.timers.retransmit ≠ seq.FAR ∨
              RtoProgressClock r' s1.clock)
        rw [hs1_clk]
        rcases hr0 with rfl | ⟨_, rfl, rfl⟩
        · obtain ⟨hz1, hz2⟩ := hdue.zwp_armed j r0 inc bb ha0 hpw hlen
          exact ⟨fun he => (hz1 he).imp id (fun h => h.imp id (fun hz3 => hz3.imp id (fun bound => bound.clock_mono hclk_le))),
                 fun hl => (hz2 hl).imp id (fun h => h.imp id (fun bound => bound.clock_mono hclk_le))⟩
        · exact ⟨fun _ => Or.inl (hready_defer armed), fun _ => Or.inl (hready_defer armed)⟩
      fin_queued_progress := fun j r' inc ha hfin => by
        obtain ⟨r0, ha0, hr0⟩ := hact_back j r' inc ha
        rcases hr0 with rfl | ⟨_, rfl, rfl⟩
        · exact (hdue.fin_queued_progress j r0 inc ha0 hfin).imp id
            (fun h => h.imp id (fun h2 => h2.imp id (fun hf => by
              change seq.FAR.val ≤ s1.clock.val + max 1000 r0.rtt.rto.val; rw [hs1_clk]; omega)))
        · exact Or.inl (hready_defer armed)
      fin_queued_ready := fun j r' inc ha hfin huna hbuf hfree => by
        obtain ⟨r0, ha0, hr0⟩ := hact_back j r' inc ha
        rcases hr0 with rfl | ⟨_, rfl, rfl⟩
        · exact hdue.fin_queued_ready j r0 inc ha0 hfin huna hbuf hfree
        · exact hready_defer armed
      unsent_progress := fun j r' inc ha hft hns hbuf huna => by
        obtain ⟨r0, ha0, hr0⟩ := hact_back j r' inc ha
        rcases hr0 with rfl | ⟨_, rfl, rfl⟩
        · exact (hdue.unsent_progress j r0 inc ha0 hft hns hbuf huna).imp id
            (fun h => h.imp id (fun hf => by
              change seq.FAR.val ≤ s1.clock.val + max 1000 r0.rtt.rto.val; rw [hs1_clk]; omega))
        · exact Or.inl (hready_defer armed)
      pending_reset_tracked := fun j r' hs' hne => by
        obtain ⟨r0, hs0, hr0⟩ := hslot_back j r' hs'
        rcases hr0 with rfl | ⟨_, rfl, rfl⟩
        · exact hdue.pending_reset_tracked j r0 hs0 hne
        · exact absurd (hRows.live_no_reset j r0 hs0 hlive)
            (by simpa only [frame, deferRow, conn.Conn.retrans, conn.Conn.timers] using hne)
      pending_report_pullable := fun j r' inc ha hnp => by
        obtain ⟨r0, ha0, hr0⟩ := hact_back j r' inc ha
        change r'.reports.pending = true ∧ s1.reports_owed = true
        rw [hs1_ro]
        rcases hr0 with rfl | ⟨_, rfl, rfl⟩
        · exact hdue.pending_report_pullable j r0 inc ha0 hnp
        · simpa only [frame, deferRow, conn.Conn.retrans, conn.Conn.timers] using hdue.pending_report_pullable j r0 inc ha0
            (by simpa only [frame, deferRow, conn.Conn.retrans, conn.Conn.timers] using hnp) }
  have hAt : (tcpHostForm config.receive_bytes key).At
      ((tcpHostForm config.receive_bytes key).clock l now) [ev] := by
    intro e he t' ht'
    simp only [List.mem_singleton] at he; subst he
    rw [← effNow_eq_clock now hci]; exact (Option.some.inj ht').symm
  have hOnTime : OnTime (tcpHostForm config.receive_bytes key) l [ev]
      ((tcpHostForm config.receive_bytes key).clock l now)
      ((tcpHostForm config.receive_bytes key).clock l now) := by
    rw [← effNow_eq_clock now hci]
    exact onTime_of_rel_same_host hci hClk' hQ' hR hRows hRows' hsame hclk_le
      (by change s1.clock.val ≤ (effNow s now).val; rw [hs1_clk]) hKept'.allowed.2.2.2.2.1
  exact ⟨s'', [ev], hdef_eq, ⟨hKept', hClk', hQ', ⟨cs, hR', hRows', hnb', hdue'⟩,
    hsame.symm ▸ hRel.no_wire_close, hsame.symm ▸ hRel.no_rtt_cleared,
    hsame.symm ▸ hRel.open_first⟩, hAt, hOnTime, rfl, hs1_clk, armed, arm,
    (hslot_iff at_ marked).mpr (Or.inl ⟨rfl, rfl⟩)⟩

/-- The selected first lower callback writes its row and records the same
retry position, clock and count in the last host incarnation. -/
theorem deferred_row_first_receipt {s : Tcp M Bf Rn Rw Ow Ls}
    {l : List (CallsEv Msg)} {h : List LayerEv} {cs : Nat → List (Inc Msg)}
    {at_ : Usize} {row : conn.Conn Bf Rn} {inc : Inc Msg} {pre : List (Inc Msg)} (now : U64)
    (rel : TcpTopRel mem laws config key s l h)
    (reads : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (active : ActiveRowInc mem laws s cs l at_ row inc)
    (last : cs (slotRecordId at_ row) = pre ++ [inc])
    (selected : s.prepared = .Row at_)
    (four : HasFourTuple row.state)
    (issUna : row.send.iss.val ≤ row.send.una.val)
    (preparedClock : (effNow s now).val ≤ row.now.val)
    (sameClock : s.deferred_mask ≠ 0#u8 → s.deferred_at = effNow s now)
    (hdtw : TcpLayerTopInv.DeferredTwLive (effNow s now) row)
    (ready : TcpLayerTopTimersChosen.canArmDeferredFirst row s.built.plan = true)
    (fresh : deferredRtoOrigin inc.agreed (entries inc.log) = none) :
    let tick := effNow s now
    let nm := slotRecordId at_ row
    let y := UInt32.ofNat s.built.plan.seq.val
    let syn := decide (row.send.una = row.send.iss)
    let entry : Entry Msg := .lowerDeferred tick.val y syn
    let afterHistory := entries inc.log ++ [entry]
    let callback : CallsEv Msg := .deferred tick.val nm
    let event := TcpLayerTopTimersChosen.firstDeferredEvent at_ row s.built.plan tick
    let afterLog := l ++ [callback, event]
    ∃ s' armed,
      (tcpTakes mem).LayerInst.deferred s now = ok s' ∧
      SlotSome mem s' at_ (deferRow armed) ∧ s'.clock = tick ∧
      Kept (tcpHostForm config.receive_bytes key) tcpReading afterLog h ∧
      HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog afterLog)
        (TcpLayerTopTimersTickReads.csAppend cs nm pre inc [.entry entry]) ∧
      NoPendingEndpointObligations tcpEndpointConfig inc.agreed afterHistory inc.start.isReopened ∧
      earliestRtoPosition inc.agreed afterHistory = some (UInt32.ofNat armed.send.una.val) ∧
      ordinaryRtoStallSince inc.agreed afterHistory y = some armed.retrans.retry_since.val ∧
      armed.retrans.retransmissions.val = min (retransmissionTimeouts inc.agreed afterHistory y) U8.max := by
  dsimp only
  obtain ⟨slot, live, lastSelected, matched⟩ := active
  let tick := effNow s now
  let nm := slotRecordId at_ row
  let callback : CallsEv Msg := .deferred tick.val nm
  let mid := l ++ [callback]
  let y := UInt32.ofNat s.built.plan.seq.val
  let syn := decide (row.send.una = row.send.iss)
  let entry : Entry Msg := .lowerDeferred tick.val y syn
  obtain ⟨s', es, run, retained, _, _, log, nowEq, armed, arm, written⟩ :=
    deferred_row_rel now at_ row rel selected slot live preparedClock sameClock hdtw
  subst es
  change s'.clock = tick at nowEq
  have sameHost : toHostLog mid = toHostLog l := by
    unfold mid
    rw [toHostLog_append]
    exact List.append_nil _
  have retained' : TcpTopRel mem laws config key s' mid h := retained
  have names : nm ∈ names (toHostLog mid) := by rw [sameHost]; exact matched.in_names
  have reads' : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig
      (toHostLog mid) cs := by rw [sameHost]; exact reads
  have calls : ∀ ev ∈ mid, ∀ t, ev.time = some t → t ≤ tick.val := by
    rw [← nowEq]
    exact calls_time_le_clock retained'.clock_inv
  have host : ∀ ev ∈ toHostLog mid, ∀ t, ev.time = some t → t ≤ tick.val := by
    rw [← nowEq]
    exact retained'.clock_inv.host_time_le
  have logged := TcpLayerTopRecoverable.entries_time_le_of_hostReads reads' host names inc
    (List.mem_of_getLast? lastSelected)
  have guards := ready
  simp only [TcpLayerTopTimersChosen.canArmDeferredFirst, Bool.and_eq_true, decide_eq_true_eq] at guards
  have flight : row.send.max = row.send.una := by tauto
  have empty : earliestOutstanding inc.agreed inc.proto = none := by
    rw [TcpLayerTopTimersTickRow.earliestOutstanding_of_row matched four issUna
      (by rw [flight]) (by rw [flight]; simp), flight, ite_eq_right (Nat.lt_irrefl _)]
  obtain ⟨kept, record, pending, _⟩ :=
    TcpLayerTopTimersTickReads.kept_append_firstDeferred retained'.kept reads' names last
      tick.val y syn calls host logged matched.not_ended matched.no_pending_obl empty fresh
  have sameEvent : TcpLayerTopTimersChosen.firstDeferredEvent at_ row s.built.plan (effNow s now) =
      .host (.conn nm ⟨some inc.pair, none, .entry entry⟩) := by
    unfold TcpLayerTopTimersChosen.firstDeferredEvent
    rw [← matched.pair_eq four]
  have history : entries (extendMany inc [.entry entry]).log = entries inc.log ++ [entry] := by
    rw [extendMany_log, TcpLayerTopDataRfc.entries_snoc_entry]
  change NoPendingEndpointObligations tcpEndpointConfig inc.agreed
    (entries (extendMany inc [.entry entry]).log) inc.start.isReopened at pending
  rw [history] at pending
  obtain ⟨position, clock, count, _⟩ :=
    TcpLayerTopTimersRtoRfc.arm_deferred_first_trace_count _ _ _ _ row armed s.built.plan tick
      inc.agreed (entries inc.log) ready arm empty fresh
  have send := (TcpLayerTopTimersChosen.arm_deferred_first_send_frame _ _ _ _ row armed
    s.built.plan tick arm).1
  have synKept : decide (armed.incarnation.send.una = armed.incarnation.send.iss) = syn := by
    rw [send]
  simp only [synKept] at position clock count
  refine ⟨s', armed, run, written, nowEq, ?_, ?_, pending, position, clock, count⟩
  · rw [sameEvent]
    simpa only [mid, callback, List.append_assoc, List.cons_append, List.nil_append] using kept
  · rw [sameEvent]
    simpa only [mid, callback, List.append_assoc, List.cons_append, List.nil_append] using record

end Deferred

/-! ## `Tcp.offer_reset` flushing a closed row's `Reset.Owed` into `self.owed` -/

section OfferReset

variable {M Bf Rn Rw Ow Ls : Type} {mem : memory.Memory M Bf Rn Rw Ow Ls}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

private theorem mem_of_mem_eraseFirstAbort (nm : Nat) :
    ∀ (l : List (Nat × QueuedReply)) (p : Nat × QueuedReply),
      p ∈ eraseFirstAbort nm l → p ∈ l
  | [], _, hp => by cases hp
  | q :: qs, p, hp => by
    unfold eraseFirstAbort at hp
    by_cases hq : (q.1 == nm) = true
    · simp only [hq, ↓reduceIte] at hp; exact List.mem_cons_of_mem q hp
    · simp only [hq, Bool.false_eq_true, ↓reduceIte, List.mem_cons] at hp
      rcases hp with rfl | hp
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem q (mem_of_mem_eraseFirstAbort nm qs p hp)

private theorem eraseFirstAbort_nodup (nm : Nat) :
    ∀ l : List (Nat × QueuedReply), (l.map Prod.fst).Nodup →
      ((eraseFirstAbort nm l).map Prod.fst).Nodup
  | [], _ => List.nodup_nil
  | (n, e) :: rest, hnd => by
    simp only [List.map_cons, List.nodup_cons] at hnd
    unfold eraseFirstAbort
    by_cases h : (n == nm) = true
    · simp only [h, ↓reduceIte]; exact hnd.2
    · simp only [h, Bool.false_eq_true, ↓reduceIte, List.map_cons, List.nodup_cons]
      refine ⟨fun hmem => hnd.1 ?_, eraseFirstAbort_nodup nm rest hnd.2⟩
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hmem
      exact List.mem_map.2 ⟨p, mem_of_mem_eraseFirstAbort nm rest p hp, rfl⟩

private theorem mem_eraseFirstAbort_iff (nm : Nat) :
    ∀ l : List (Nat × QueuedReply), (l.map Prod.fst).Nodup →
      ∀ nm' e, (nm', e) ∈ eraseFirstAbort nm l ↔ (nm', e) ∈ l ∧ nm' ≠ nm
  | [], _, nm', e => by simp [eraseFirstAbort]
  | (n, e0) :: rest, hnd, nm', e => by
    simp only [List.map_cons, List.nodup_cons] at hnd
    unfold eraseFirstAbort
    by_cases h : (n == nm) = true
    · have hneq : n = nm := by simpa using h
      subst hneq
      simp only [h, ↓reduceIte, List.mem_cons]
      constructor
      · intro hmem
        refine ⟨Or.inr hmem, fun heq => hnd.1 ?_⟩
        subst heq; exact List.mem_map.2 ⟨(nm', e), hmem, rfl⟩
      · rintro ⟨hmem | hmem, hne⟩
        · cases hmem; exact absurd rfl hne
        · exact hmem
    · have hne_n : n ≠ nm := by simpa using h
      simp only [h, Bool.false_eq_true, ↓reduceIte, List.mem_cons]
      rw [mem_eraseFirstAbort_iff nm rest hnd.2 nm' e]
      constructor
      · rintro (heq | ⟨hmem, hne⟩)
        · cases heq; exact ⟨Or.inl rfl, hne_n⟩
        · exact ⟨Or.inr hmem, hne⟩
      · rintro ⟨heq | hmem, hne⟩
        · exact Or.inl heq
        · exact Or.inr ⟨hmem, hne⟩

private theorem find_aborts_of_mem_nodup (nm : Nat) (e : QueuedReply) :
    ∀ l : List (Nat × QueuedReply), (l.map Prod.fst).Nodup → (nm, e) ∈ l →
      l.find? (fun p => p.1 == nm) = some (nm, e)
  | [], _, hmem => by cases hmem
  | (n, e0) :: rest, hnd, hmem => by
    simp only [List.map_cons, List.nodup_cons] at hnd
    simp only [List.find?]
    rcases List.mem_cons.1 hmem with heq | hrest
    · cases heq; simp
    · have hne : n ≠ nm := fun heq => by
        subst heq; exact hnd.1 (List.mem_map.2 ⟨(n, e), hrest, rfl⟩)
      have hb : (n == nm) = false := by simp [hne]
      simp only [hb]
      exact find_aborts_of_mem_nodup nm e rest hnd.2 hrest

/-- Wire header length of a queued `Owed` reset (`32` with Timestamps, `20` without). -/
def owedHdrLen (o : Owed) : Usize :=
  if o.ts_present then 32#usize else fictionet_proto_tcp.segment.FIXED_LEN

private theorem owe_with_reset_exact
    (s : Tcp M Bf Rn Rw Ow Ls) (ends : conn.Ends) (sq : U32) (tos : U8) (hop : Option U8)
    (ts_present : Bool) (ts_val ts_ecr : U32)
    (hcap_ok : ((owedLaw laws).view s.owed).length ≤ Usize.max / 2)
    (hstart : s.owed_start.val < ((owedLaw laws).view s.owed).length)
    (hroom : s.owed_len.val < ((owedLaw laws).view s.owed).length) :
    let cap := ((owedLaw laws).view s.owed).length
    let idx := (s.owed_start.val + s.owed_len.val) % cap
    ∃ s2, Tcp.owe_with_ts mem s ends (.Reset sq) tos hop ts_present ts_val ts_ecr = ok s2 ∧
      s2.rows = s.rows ∧ s2.clock = s.clock ∧ s2.turn = s.turn ∧
      s2.key = s.key ∧ s2.reports_owed = s.reports_owed ∧ s2.advice_owed = s.advice_owed ∧
      s2.deferred_mask = s.deferred_mask ∧ s2.deferred_at = s.deferred_at ∧
      s2.owed_start = s.owed_start ∧
      s2.owed_len.val = s.owed_len.val + 1 ∧
      ((owedLaw laws).view s2.owed).length = cap ∧
      ∀ j, j < cap →
        ((owedLaw laws).view s2.owed).val[j]? =
          if j = idx then some (abortResetOwed ends sq tos hop ts_present ts_val ts_ecr)
          else ((owedLaw laws).view s.owed).val[j]? := by
  set cap := ((owedLaw laws).view s.owed).length
  set idx := (s.owed_start.val + s.owed_len.val) % cap
  obtain ⟨back, hmut, hback⟩ := (owedLaw laws).as_mut s.owed
  have hlen_places : (Slice.len ((owedLaw laws).view s.owed)).val = cap := Slice.len_val _
  have hnge : ¬ (s.owed_len ≥ Slice.len ((owedLaw laws).view s.owed)) := by
    intro hge; have : (Slice.len ((owedLaw laws).view s.owed)).val ≤ s.owed_len.val := hge; omega
  obtain ⟨at_, hat, hatv⟩ :=
    ok_of_spec (UScalar.add_spec (x := s.owed_start) (y := s.owed_len) (by scalar_tac))
  have hat1_ex : ∃ at1 : Usize,
      (if at_ ≥ Slice.len ((owedLaw laws).view s.owed)
        then at_ - Slice.len ((owedLaw laws).view s.owed) else ok at_) = ok at1 ∧
      at1.val = idx := by
    by_cases hge : at_ ≥ Slice.len ((owedLaw laws).view s.owed)
    · have hgev : cap ≤ at_.val := by rw [← hlen_places]; exact hge
      obtain ⟨d, hd, _⟩ :=
        ok_of_spec (UScalar.sub_spec (x := at_) (y := Slice.len ((owedLaw laws).view s.owed)) (by omega))
      have hdv : d.val = at_.val - (Slice.len ((owedLaw laws).view s.owed)).val := (sub_ok _ _ d hd).2
      refine ⟨d, by simp only [hge, ↓reduceIte, hd], ?_⟩
      rw [hdv, hlen_places, hatv]
      have hlt2 : s.owed_start.val + s.owed_len.val < 2 * cap := by omega
      have hmod : (s.owed_start.val + s.owed_len.val) % cap =
          s.owed_start.val + s.owed_len.val - cap := by
        have h1 : (s.owed_start.val + s.owed_len.val - cap) % cap =
            s.owed_start.val + s.owed_len.val - cap := Nat.mod_eq_of_lt (by omega)
        have h2 : s.owed_start.val + s.owed_len.val =
            (s.owed_start.val + s.owed_len.val - cap) + cap := by omega
        conv_lhs => rw [h2, Nat.add_mod_right, h1]
      exact hmod.symm
    · have hltv : at_.val < cap := by
        have : ¬ (Slice.len ((owedLaw laws).view s.owed)).val ≤ at_.val := hge; omega
      refine ⟨at_, by simp only [hge, ↓reduceIte], ?_⟩
      rw [hatv]; exact (Nat.mod_eq_of_lt (by omega)).symm
  obtain ⟨at1, hat1, hat1v⟩ := hat1_ex
  have hat1_lt : at1.val < ((owedLaw laws).view s.owed).length := by
    rw [hat1v]; exact Nat.mod_lt _ (by omega)
  let item : Owed := abortResetOwed ends sq tos hop ts_present ts_val ts_ecr
  obtain ⟨places1, hupd, hupd_eq⟩ :=
    ok_of_spec (Slice.update_spec ((owedLaw laws).view s.owed) at1 item hat1_lt)
  have hlen1 : places1.length = cap := by rw [hupd_eq]; simp [Slice.length, cap]
  obtain ⟨i, hi, hiv⟩ :=
    ok_of_spec (UScalar.add_spec (x := s.owed_len) (y := 1#usize) (by scalar_tac))
  have hiv' : i.val = s.owed_len.val + 1 := by simpa using hiv
  let s2 : Tcp M Bf Rn Rw Ow Ls := { s with owed := back places1, owed_len := i }
  have howe : Tcp.owe_with_ts mem s ends (.Reset sq) tos hop ts_present ts_val ts_ecr = ok s2 := by
    unfold Tcp.owe_with_ts
    rw [hmut, bind_ok]
    dsimp only [item, abortResetOwed] at hupd
    simp only [uncurry_apply_pair, hnge, ↓reduceIte, hat, bind_ok, hat1, hupd, hi, s2]
  refine ⟨s2, howe, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hiv', ?_, ?_⟩
  · change ((owedLaw laws).view (back places1)).length = cap
    rw [hback places1 hlen1]; exact hlen1
  · intro j hj
    change ((owedLaw laws).view (back places1)).val[j]? = _
    rw [hback places1 hlen1, hupd_eq, Slice.set_val_eq]
    by_cases hjeq : j = (s.owed_start.val + s.owed_len.val) % cap
    · simp only [hjeq, ↓reduceIte]
      have hat1v' : at1.val = (s.owed_start.val + s.owed_len.val) % cap := hat1v
      rw [← hat1v']
      exact List.getElem?_set_self (by simpa [Slice.length] using hat1_lt)
    · simp only [hjeq, ↓reduceIte]
      have hat1v' : at1.val = (s.owed_start.val + s.owed_len.val) % cap := hat1v
      exact List.getElem?_set_ne (by rw [hat1v']; exact Ne.symm hjeq)

/-- `Tcp.offer_reset` flushing a closed row's `Reset.Owed` into `self.owed`,
logging `[.flushAbort (effNow s now).val (slotRecordId at_ row)]`.
Requires `s.owed_len.val < cap` (guaranteed by `#174`'s full-ring guard). -/
theorem offer_reset_rel {s : Tcp M Bf Rn Rw Ow Ls} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (at_ : Usize) (row : conn.Conn Bf Rn)
    (ends : conn.Ends) (sq : U32) (tos : U8) (hop : Option U8)
    (ts_p : Bool) (ts_v ts_e : U32)
    (hRel : TcpTopRel mem laws config key s l h)
    (hslot : SlotSome mem s at_ row)
    (hrst : row.reset = conn.Reset.Owed ends sq tos hop ts_p ts_v ts_e)
    (hroom : s.owed_len.val < ((owedLaw laws).view s.owed).length) :
    let o_head : Owed :=
      if s.owed_len = 0#usize then abortResetOwed ends sq tos hop ts_p ts_v ts_e
      else ((owedLaw laws).view s.owed).val[s.owed_start.val]'hRel.clock_inv.owed_start_lt
    ∃ s' es, Tcp.offer_reset mem s at_ now = ok (some (owedHdrLen o_head), s') ∧
      s'.prepared = Prepared.Reset ∧
      0 < s'.owed_len.val ∧
      s'.clock = effNow s now ∧
      s'.deferred_mask = s.deferred_mask ∧
      s'.deferred_at = s.deferred_at ∧
      TcpTopRel mem laws config key s' (l ++ es) h ∧
      (tcpHostForm config.receive_bytes key).At ((tcpHostForm config.receive_bytes key).clock l now) es ∧
      OnTime (tcpHostForm config.receive_bytes key) l es
        ((tcpHostForm config.receive_bytes key).clock l now)
        ((tcpHostForm config.receive_bytes key).clock l now) ∧
      Slice.index_usize ((owedLaw laws).view s'.owed) s'.owed_start = ok o_head := by
  dsimp only
  obtain ⟨cs, hR, hRows, hnb, hdue⟩ := hRel.witness
  have hci := hRel.clock_inv
  have hq := hRel.host_queue
  obtain ⟨n, hn, hcfg⟩ := hRows.count_ok
  obtain ⟨n_at, hcnt_at, hlt_at, hrow_at⟩ := hslot
  rw [hn] at hcnt_at; obtain rfl := ok_inj hcnt_at
  have hat_lt : at_.val < n.val := hlt_at
  have hslot' : SlotSome mem s at_ row := ⟨n, hn, hat_lt, hrow_at⟩
  have hclosed : row.state = conn.State.Closed := by
    by_contra hne
    exact absurd (hRows.live_no_reset at_ row hslot' hne) (by rw [hrst]; intro h0; cases h0)
  let s1 := stepped s now
  have hs1_rows : s1.rows = s.rows := by unfold s1 stepped; split <;> rfl
  have hs1_clk : s1.clock = effNow s now := stepped_clock s now
  have hs1_ow : s1.owed = s.owed := by unfold s1 stepped; split <;> rfl
  have hs1_os : s1.owed_start = s.owed_start := by unfold s1 stepped; split <;> rfl
  have hs1_ol : s1.owed_len = s.owed_len := by unfold s1 stepped; split <;> rfl
  have hs1_dm : s1.deferred_mask = s.deferred_mask := by unfold s1 stepped; split <;> rfl
  have hs1_da : s1.deferred_at = s.deferred_at := by unfold s1 stepped; split <;> rfl
  have hs1_ro : s1.reports_owed = s.reports_owed := by unfold s1 stepped; split <;> rfl
  have hs1_ao : s1.advice_owed = s.advice_owed := by unfold s1 stepped; split <;> rfl
  have hs1_key : s1.key = s.key := by unfold s1 stepped; split <;> rfl
  have hs1_turn : s1.turn = s.turn := by unfold s1 stepped; split <;> rfl
  obtain ⟨o0, back0, hrow0, hmut0⟩ := laws.rows.1 s.rows at_
  rw [hrow_at] at hrow0; obtain rfl := (ok_inj hrow0).symm
  let r2 : conn.Conn Bf Rn := { row with incarnation.state := conn.State.Closed, owes := false, reset := conn.Reset.None }
  obtain ⟨hc1, hread1⟩ := laws.rows.2.1 s.rows at_ row back0 hmut0 r2
  rw [hn] at hc1
  let s1r : Tcp M Bf Rn Rw Ow Ls := { s1 with rows := back0 (some r2) }
  obtain ⟨s2, howe2, h2_rows, h2_clk, h2_turn, h2_key, h2_ro, h2_ao, h2_dm, h2_da, h2_os, h2_ol, h2_cap, h2_get⟩ :=
    owe_with_reset_exact (mem := mem) (laws := laws) s1r ends sq tos hop ts_p ts_v ts_e
      (by change ((owedLaw laws).view s1.owed).length ≤ _; rw [hs1_ow]; exact hci.owed_cap_ok)
      (by change s1.owed_start.val < ((owedLaw laws).view s1.owed).length; rw [hs1_ow, hs1_os]; exact hci.owed_start_lt)
      (by change s1.owed_len.val < ((owedLaw laws).view s1.owed).length; rw [hs1_ow, hs1_ol]; exact hroom)
  dsimp only [s1r] at h2_rows h2_clk h2_turn h2_key h2_ro h2_ao h2_dm h2_da h2_os h2_ol h2_cap h2_get
  rw [hs1_ol] at h2_ol
  rw [hs1_ow] at h2_cap
  rw [hs1_ow, hs1_os, hs1_ol] at h2_get
  let s' : Tcp M Bf Rn Rw Ow Ls := { s2 with prepared := Prepared.Reset }
  have hstart2 : s2.owed_start.val < ((owedLaw laws).view s2.owed).length := by
    rw [h2_os, hs1_os, h2_cap]; exact hci.owed_start_lt
  obtain ⟨o1, ho1, ho1v⟩ :=
    ok_of_spec (Slice.index_usize_spec ((owedLaw laws).view s2.owed) s2.owed_start hstart2)
  have ho1_eq : o1 = (if s.owed_len = 0#usize
      then abortResetOwed ends sq tos hop ts_p ts_v ts_e
      else ((owedLaw laws).view s.owed).val[s.owed_start.val]'hci.owed_start_lt) := by
    have hget1 := h2_get s.owed_start.val hci.owed_start_lt
    have hidx1 : ((owedLaw laws).view s2.owed).val[s.owed_start.val]? = some o1 := by
      have h1 : s2.owed_start.val = s.owed_start.val := by rw [h2_os, hs1_os]
      rw [← h1, List.getElem?_eq_getElem hstart2, ho1v]
    rw [hidx1] at hget1
    by_cases hlen0 : s.owed_len = 0#usize
    · have hmod : s.owed_start.val =
          (s.owed_start.val + s.owed_len.val) % ((owedLaw laws).view s.owed).length := by
        rw [hlen0]; change s.owed_start.val = (s.owed_start.val + 0) % _
        rw [Nat.add_zero, Nat.mod_eq_of_lt hci.owed_start_lt]
      rw [← hmod] at hget1
      simp only [hlen0, ↓reduceIte] at hget1 ⊢
      exact Option.some.inj hget1
    · have hlen_pos : 0 < s.owed_len.val := by
        have hnv : s.owed_len.val ≠ 0 := fun h0 => hlen0 (UScalar.eq_of_val_eq h0)
        omega
      have hne_mod : s.owed_start.val ≠
          (s.owed_start.val + s.owed_len.val) % ((owedLaw laws).view s.owed).length := by
        set cap := ((owedLaw laws).view s.owed).length
        have hstart_lt : s.owed_start.val < cap := hci.owed_start_lt
        have hroom_lt : s.owed_len.val < cap := hroom
        by_cases hlt : s.owed_start.val + s.owed_len.val < cap
        · rw [Nat.mod_eq_of_lt hlt]; omega
        · have hsub : s.owed_start.val + s.owed_len.val =
              (s.owed_start.val + s.owed_len.val - cap) + cap := by omega
          have hmod : (s.owed_start.val + s.owed_len.val) % cap =
              s.owed_start.val + s.owed_len.val - cap := by
            conv_lhs => rw [hsub, Nat.add_mod_right]
            exact Nat.mod_eq_of_lt (by omega)
          rw [hmod]; omega
      simp only [hlen0, hne_mod, ↓reduceIte, List.getElem?_eq_getElem hci.owed_start_lt] at hget1 ⊢
      exact Option.some.inj hget1
  have hadd12 : fictionet_proto_tcp.segment.FIXED_LEN + 12#usize = ok 32#usize := by
    have hspec := UScalar.add_spec (x := fictionet_proto_tcp.segment.FIXED_LEN) (y := 12#usize)
      (by unfold fictionet_proto_tcp.segment.FIXED_LEN; scalar_tac)
    obtain ⟨v, hv, hvv⟩ := ok_of_spec hspec
    rw [hv]; congr 1; apply UScalar.eq_of_val_eq
    have hfv : fictionet_proto_tcp.segment.FIXED_LEN.val = 20 := by
      simp [fictionet_proto_tcp.segment.FIXED_LEN]
    have h12 : (12#usize : Usize).val = 12 := rfl
    have h32 : (32#usize : Usize).val = 32 := rfl
    omega
  have hoffer : Tcp.offer_reset mem s at_ now = ok (some (owedHdrLen
      (if s.owed_len = 0#usize then abortResetOwed ends sq tos hop ts_p ts_v ts_e
       else ((owedLaw laws).view s.owed).val[s.owed_start.val]'hci.owed_start_lt)), s') := by
    unfold Tcp.offer_reset
    rw [(owedLaw laws).as_ref, bind_ok]
    have hnot_ge : ¬ (s.owed_len >= Slice.len ((owedLaw laws).view s.owed)) := by
      intro hge
      have hgev : (Slice.len ((owedLaw laws).view s.owed)).val ≤ s.owed_len.val := hge
      rw [Slice.len_val] at hgev; omega
    simp only [hnot_ge, ↓reduceIte]
    rw [step_clock_eq, bind_ok]
    have hsr : (stepped s now).rows = s.rows := hs1_rows
    simp only [uncurry_apply_pair, hsr, hmut0, bind_ok, hrst, hclosed, ↓reduceIte]
    change (do let self2 ← Tcp.owe_with_ts mem s1r ends (arrive.Reply.Reset sq) tos hop ts_p ts_v ts_e
               let s2_sl ← mem.coreconvertAsRefSelf_OwedSliceOwedInst.as_ref self2.owed
               let o1_v ← Slice.index_usize s2_sl self2.owed_start
               if o1_v.ts_present = true then do
                 let i1 ← fictionet_proto_tcp.segment.FIXED_LEN + 12#usize
                 ok (some i1, { self2 with prepared := Prepared.Reset })
               else
                 ok (some fictionet_proto_tcp.segment.FIXED_LEN, { self2 with prepared := Prepared.Reset })) = _
    cases hts : (if s.owed_len = 0#usize then abortResetOwed ends sq tos hop ts_p ts_v ts_e
        else ((owedLaw laws).view s.owed).val[s.owed_start.val]'hci.owed_start_lt).ts_present <;>
      simp [howe2, (owedLaw laws).as_ref, ho1, ho1_eq, owedHdrLen, hts, hadd12, s']
  let nm := slotRecordId at_ row
  let ev : CallsEv Msg := .flushAbort (effNow s now).val nm
  have hclk_le : s.clock.val ≤ (effNow s now).val := by rw [effNow_val]; exact Nat.le_max_right _ _
  have hsame : toHostLog (l ++ [ev]) = toHostLog l := by rw [toHostLog_append]; simp [toHostLog, ev]
  have hnd : NonDecreasing (l ++ [ev]) :=
    nonDecreasing_append_singleton hci.non_decreasing
      (fun e he ta hta => le_trans (calls_time_le_clock hci e he ta hta) hclk_le) rfl
  obtain ⟨ost, host, host_len, host_rep, host_nd, host_ab1, host_ab2⟩ := hq.owed_match
  obtain ⟨entry, hentry_mem, hentry_m⟩ := host_ab2 at_ row ends sq tos hop ts_p ts_v ts_e hslot' hrst
  have hfind := find_aborts_of_mem_nodup nm entry ost.aborts host_nd hentry_mem
  let ost' : OwedState :=
    { replies := ost.replies ++ [entry], aborts := eraseFirstAbort nm ost.aborts }
  have host' : owedState (l ++ [ev]) = some ost' := by
    unfold owedState at host ⊢
    rw [owedFrom_append, host]
    simp only [Option.bind_some, owedFrom, HostCalls.owedStep, ev, hfind, ost']
  obtain ⟨prs, hprs, hprs_rest⟩ := hq.pending_reports_match
  have hprs' : pendingReports (l ++ [ev]) = some prs := by
    unfold pendingReports at hprs ⊢; rw [pendingReportsFrom_append, hprs]; rfl
  have hKept' : Kept (tcpHostForm config.receive_bytes key) tcpReading (l ++ [ev]) h :=
    kept_append_same_host_silent hRel.kept (by simp [toHostLog, ev]) rfl rfl rfl rfl
      ⟨ost', host'⟩ ⟨prs, hprs'⟩ hnd
  have hslot_iff : ∀ j r', SlotSome mem s' j r' ↔
      (j = at_ ∧ r' = r2) ∨ (j ≠ at_ ∧ SlotSome mem s j r') := by
    intro j r'
    unfold SlotSome
    change (∃ n', mem.fictionet_corelayerRowsSelf_RowsConnInst.count s2.rows = ok n' ∧ j.val < n'.val ∧
      mem.fictionet_corelayerRowsSelf_RowsConnInst.row s2.rows j = ok (some r')) ↔ _
    rw [h2_rows]
    constructor
    · rintro ⟨n', hn', hjlt, hr'⟩
      rw [hc1] at hn'; obtain rfl := ok_inj hn'
      rw [hread1 j] at hr'
      by_cases hj : j = at_
      · subst hj; simp only [↓reduceIte] at hr'
        exact Or.inl ⟨rfl, (Option.some.inj (ok_inj hr')).symm⟩
      · simp only [hj, ↓reduceIte] at hr'
        exact Or.inr ⟨hj, n, hn, hjlt, hr'⟩
    · rintro (⟨rfl, rfl⟩ | ⟨hne, n', hn', hjlt, hr'⟩)
      · refine ⟨n, hc1, hat_lt, ?_⟩
        rw [hread1 j]; simp
      · rw [hn] at hn'; obtain rfl := ok_inj hn'
        refine ⟨n, hc1, hjlt, ?_⟩
        rw [hread1 j]; simp [hne, hr']
  have hslot_back : ∀ j r', SlotSome mem s' j r' →
      ∃ r0, SlotSome mem s j r0 ∧ (r0 = r' ∨ (j = at_ ∧ r0 = row ∧ r' = r2)) := by
    intro j r' hs'
    rcases (hslot_iff j r').1 hs' with ⟨rfl, rfl⟩ | ⟨_, hs0⟩
    · exact ⟨row, hslot', Or.inr ⟨rfl, rfl, rfl⟩⟩
    · exact ⟨r', hs0, Or.inl rfl⟩
  have hslot_fwd : ∀ j r0, SlotSome mem s j r0 →
      SlotSome mem s' j (if j = at_ then r2 else r0) := by
    intro j r0 hs0
    by_cases hj : j = at_
    · subst hj
      simp only [↓reduceIte]
      exact (hslot_iff j r2).2 (Or.inl ⟨rfl, rfl⟩)
    · simp only [hj, ↓reduceIte]
      exact (hslot_iff j r0).2 (Or.inr ⟨hj, hs0⟩)
  have hClk' : ClockInv mem laws config.receive_bytes key s' (l ++ [ev]) :=
    { key_eq := by change s2.key = key; rw [h2_key, hs1_key]; exact hci.key_eq
      non_decreasing := hnd
      clock_eq := by
        change s2.clock.val = (tcpHostForm config.receive_bytes key).latest (l ++ [ev])
        rw [h2_clk, hs1_clk, latest_append, latest_singleton _ _ (effNow s now).val rfl, ← hci.clock_eq]
        omega
      host_time_le := fun e he ta hta => by
        rw [hsame] at he
        change ta ≤ s2.clock.val; rw [h2_clk, hs1_clk]
        exact le_trans (hci.host_time_le e he ta hta) hclk_le
      owed_cap_pos := by change 0 < ((owedLaw laws).view s2.owed).length; rw [h2_cap]; exact hci.owed_cap_pos
      owed_cap_ok := by change ((owedLaw laws).view s2.owed).length ≤ _; rw [h2_cap]; exact hci.owed_cap_ok
      owed_len_le := by change s2.owed_len.val ≤ ((owedLaw laws).view s2.owed).length; rw [h2_ol, h2_cap]; omega
      owed_start_lt := by change s2.owed_start.val < ((owedLaw laws).view s2.owed).length; rw [h2_os, hs1_os, h2_cap]; exact hci.owed_start_lt
      turn_bound := fun n' hn' hpos => by
        change mem.fictionet_corelayerRowsSelf_RowsConnInst.count s2.rows = ok n' at hn'
        rw [h2_rows, hc1] at hn'; obtain rfl := ok_inj hn'
        change s2.turn.val < n.val; rw [h2_turn, hs1_turn]
        exact hci.turn_bound n hn hpos
      deferred_clock := fun hne => by
        change s2.deferred_mask ≠ 0#u8 at hne; rw [h2_dm, hs1_dm] at hne
        change s2.deferred_at.val ≤ s2.clock.val; rw [h2_da, hs1_da, h2_clk, hs1_clk]
        exact le_trans (hci.deferred_clock hne) hclk_le
      row_now_le := fun j r' hs' => by
        obtain ⟨r0, hs0, hr0⟩ := hslot_back j r' hs'
        change r'.now.val ≤ s2.clock.val; rw [h2_clk, hs1_clk]
        rcases hr0 with rfl | ⟨_, rfl, rfl⟩ <;> exact le_trans (hci.row_now_le j r0 hs0) hclk_le
      row_ecn_hold_clock := fun j r' hs' => by
        obtain ⟨r0, hs0, slot⟩ := hslot_back j r' hs'
        change EcnHoldClock r' s2.clock
        rw [h2_clk, hs1_clk]
        rcases slot with rfl | ⟨_, rfl, rfl⟩
        · exact (hci.row_ecn_hold_clock j r0 hs0).clock_mono hclk_le
        · exact EcnHoldClock.of_closed rfl
      row_fresh_isn := fun j r' hs' => by
        obtain ⟨r0, hs0, slot⟩ := hslot_back j r' hs'
        change FreshIsnClock _ r' s2.clock
        rw [h2_clk, hs1_clk]
        rcases slot with rfl | ⟨_, rfl, rfl⟩
        · exact (hci.row_fresh_isn j r0 hs0).clock_mono hclk_le
        · exact FreshIsnClock.of_closed rfl }
  have hQ' : HostQueueInv mem laws s' (l ++ [ev]) :=
    { owed_match := by
        refine ⟨ost', host', ?_, ?_, eraseFirstAbort_nodup nm ost.aborts host_nd, ?_, ?_⟩
        · change (ost.replies ++ [entry]).length = s2.owed_len.val
          rw [List.length_append, List.length_singleton, host_len, h2_ol]
        · intro k hk
          change k < s2.owed_len.val at hk; rw [h2_ol] at hk
          change ∃ item ent,
            ((owedLaw laws).view s2.owed).val[(s2.owed_start.val + k) % ((owedLaw laws).view s2.owed).length]? = some item ∧
            (ost.replies ++ [entry])[k]? = some ent ∧ OwedItemMatches item ent
          rw [h2_os, hs1_os, h2_cap]
          set cap := ((owedLaw laws).view s.owed).length
          have hidx_lt : (s.owed_start.val + k) % cap < cap := Nat.mod_lt _ hci.owed_cap_pos
          rw [h2_get _ hidx_lt]
          by_cases hk_last : k = s.owed_len.val
          · subst hk_last
            simp only [↓reduceIte]
            refine ⟨abortResetOwed ends sq tos hop ts_p ts_v ts_e, entry, rfl, ?_, hentry_m⟩
            rw [List.getElem?_append_right (by omega), host_len, Nat.sub_self]; rfl
          · have hk_lt : k < s.owed_len.val := by omega
            have hstart_lt : s.owed_start.val < cap := hci.owed_start_lt
            have hroom_lt : s.owed_len.val < cap := hroom
            have hne_mod : (s.owed_start.val + k) % cap ≠ (s.owed_start.val + s.owed_len.val) % cap := by
              intro heq
              have h1 : (s.owed_start.val + k) % cap =
                  if s.owed_start.val + k < cap then s.owed_start.val + k
                  else s.owed_start.val + k - cap := by
                split
                · exact Nat.mod_eq_of_lt (by omega)
                · have hlt2 : s.owed_start.val + k < 2 * cap := by omega
                  have hsub : s.owed_start.val + k = (s.owed_start.val + k - cap) + cap := by omega
                  conv_lhs => rw [hsub, Nat.add_mod_right]
                  exact Nat.mod_eq_of_lt (by omega)
              have h2 : (s.owed_start.val + s.owed_len.val) % cap =
                  if s.owed_start.val + s.owed_len.val < cap then s.owed_start.val + s.owed_len.val
                  else s.owed_start.val + s.owed_len.val - cap := by
                split
                · exact Nat.mod_eq_of_lt (by omega)
                · have hlt2 : s.owed_start.val + s.owed_len.val < 2 * cap := by omega
                  have hsub : s.owed_start.val + s.owed_len.val = (s.owed_start.val + s.owed_len.val - cap) + cap := by omega
                  conv_lhs => rw [hsub, Nat.add_mod_right]
                  exact Nat.mod_eq_of_lt (by omega)
              rw [h1, h2] at heq
              split at heq <;> split at heq <;> omega
            simp only [hne_mod, ↓reduceIte]
            obtain ⟨item, ent, hitem, hent, hm⟩ := host_rep k hk_lt
            refine ⟨item, ent, hitem, ?_, hm⟩
            rw [List.getElem?_append_left (by omega)]
            exact hent
        · intro nm' ent hmem
          obtain ⟨hmem_old, hne_nm⟩ := (mem_eraseFirstAbort_iff nm ost.aborts host_nd nm' ent).1 hmem
          obtain ⟨j, r0, e', sq', tos', hop', ts_p', ts_v', ts_e', hs0, hid, hrs0, hm⟩ := host_ab1 nm' ent hmem_old
          have hj_ne : j ≠ at_ := by
            intro heq; subst heq
            obtain ⟨_, _, _, hr0⟩ := hs0
            have hreq : r0 = row := Option.some.inj (ok_inj (hr0.symm.trans hrow_at))
            subst hreq; exact hne_nm hid.symm
          exact ⟨j, r0, e', sq', tos', hop', ts_p', ts_v', ts_e', (hslot_iff j r0).2 (Or.inr ⟨hj_ne, hs0⟩), hid, hrs0, hm⟩
        · intro j r' e' sq' tos' hop' ts_p' ts_v' ts_e' hs' hrs'
          rcases (hslot_iff j r').1 hs' with ⟨rfl, rfl⟩ | ⟨hj_ne, hs0⟩
          · cases hrs'
          · obtain ⟨ent, hent_mem, hm⟩ := host_ab2 j r' e' sq' tos' hop' ts_p' ts_v' ts_e' hs0 hrs'
            have hne_nm : slotRecordId j r' ≠ nm := fun heq =>
              hj_ne (congrArg fictionet_interface_streams.tcp.TcpName.row (tcpNameId_inj heq))
            exact ⟨ent, (mem_eraseFirstAbort_iff nm ost.aborts host_nd _ ent).2 ⟨hent_mem, hne_nm⟩, hm⟩
      deferred_rows_sync := by
        rintro ⟨j, r', hs', hst, hbit⟩
        change (s2.deferred_mask &&& DEFERRED_ROWS) ≠ 0#u8; rw [h2_dm, hs1_dm]
        rcases (hslot_iff j r').1 hs' with ⟨rfl, rfl⟩ | ⟨_, hs0⟩
        · exact absurd rfl hst
        · exact hq.deferred_rows_sync ⟨j, r', hs0, hst, hbit⟩
      deferred_row_logged := fun j r' hs' hst hbit => by
        change CallsEv.deferred s2.deferred_at.val (slotRecordId j r') ∈ l ++ [ev]
        rw [h2_da, hs1_da]
        rcases (hslot_iff j r').1 hs' with ⟨rfl, rfl⟩ | ⟨_, hs0⟩
        · exact absurd rfl hst
        · exact List.mem_append_left _ (hq.deferred_row_logged j r' hs0 hst hbit)
      deferred_tw_live := fun j r' hs' hst hbit => by
        change TcpLayerTopInv.DeferredTwLive s2.deferred_at r'
        rw [h2_da, hs1_da]
        rcases (hslot_iff j r').1 hs' with ⟨rfl, rfl⟩ | ⟨_, hs0⟩
        · exact absurd rfl hst
        · deferred_tw (hq.deferred_tw_live j r' hs0 hst hbit)
      deferred_owed_imp := fun _ => by change 0 < s2.owed_len.val; rw [h2_ol]; omega
      deferred_mask_bits := by
        change (s2.deferred_mask &&& ~~~(DEFERRED_ROWS ||| DEFERRED_OWED)) = 0#u8
        rw [h2_dm, hs1_dm]; exact hq.deferred_mask_bits
      deferred_at_far := fun h0 => by
        change s2.deferred_mask = 0#u8 at h0; rw [h2_dm, hs1_dm] at h0
        change s2.deferred_at = seq.FAR; rw [h2_da, hs1_da]; exact hq.deferred_at_far h0
      reports_owed_sound := fun hr j r' hs' => by
        change s2.reports_owed = false at hr; rw [h2_ro, hs1_ro] at hr
        obtain ⟨r0, hs0, hr0⟩ := hslot_back j r' hs'
        rcases hr0 with rfl | ⟨_, rfl, rfl⟩ <;> exact hq.reports_owed_sound hr j r0 hs0
      advice_owed_sound := fun ha j r' hs' => by
        change s2.advice_owed = false at ha; rw [h2_ao, hs1_ao] at ha
        obtain ⟨r0, hs0, hr0⟩ := hslot_back j r' hs'
        rcases hr0 with rfl | ⟨_, rfl, rfl⟩ <;> exact hq.advice_owed_sound ha j r0 hs0
      pending_reports_match := by
        obtain ⟨hndp, hp2, hp3⟩ := hprs_rest
        refine ⟨prs, hprs', hndp, fun j r' hs' => by
            obtain ⟨r0, hs0, hr0⟩ := hslot_back j r' hs'
            rcases hr0 with rfl | ⟨_, rfl, rfl⟩ <;> exact hp2 j r0 hs0,
          fun nm' r => by
            rw [hp3 nm' r]
            constructor
            · rintro ⟨j, r0, hs0, hid, hr⟩
              refine ⟨j, if j = at_ then r2 else r0, hslot_fwd j r0 hs0, ?_, ?_⟩
              · split
                · rename_i hj; subst hj
                  obtain ⟨_, _, _, hr0⟩ := hs0
                  have hreq : r0 = row := Option.some.inj (ok_inj (hr0.symm.trans hrow_at))
                  subst hreq; exact hid
                · exact hid
              · split
                · rename_i hj; subst hj
                  obtain ⟨_, _, _, hr0⟩ := hs0
                  have hreq : r0 = row := Option.some.inj (ok_inj (hr0.symm.trans hrow_at))
                  subst hreq; exact hr
                · exact hr
            · rintro ⟨j, r', hs', hid, hr⟩
              obtain ⟨r0, hs0, hr0⟩ := hslot_back j r' hs'
              rcases hr0 with rfl | ⟨_, rfl, rfl⟩ <;> exact ⟨j, r0, hs0, hid, hr⟩⟩ }
  have hR' : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig
      (toHostLog (l ++ [ev])) cs := by rw [hsame]; exact hR
  have hact_back : ∀ j r' inc, ActiveRowInc mem laws s' cs (l ++ [ev]) j r' inc →
      ActiveRowInc mem laws s cs l j r' inc := by
    intro j r' inc ⟨hs', hst, hlast, hm⟩
    rcases (hslot_iff j r').1 hs' with ⟨rfl, rfl⟩ | ⟨_, hs0⟩
    · exact absurd rfl hst
    · exact ⟨hs0, hst, hlast, rmi_same_host _ _ hsame.symm hm⟩
  have hRows' : RowsInv mem laws config key s' cs (l ++ [ev]) :=
    { count_ok := ⟨n, by change mem.fictionet_corelayerRowsSelf_RowsConnInst.count s2.rows = ok n; rw [h2_rows]; exact hc1, hcfg⟩
      gen_mono := fun j r' g hs' hg => by
        rw [hsame] at hg
        obtain ⟨r0, hs0, hr0⟩ := hslot_back j r' hs'
        rcases hr0 with rfl | ⟨_, rfl, rfl⟩ <;> exact hRows.gen_mono j r0 g hs0 hg
      cold_mask_sound := fun j r' hs' => by
        obtain ⟨r0, hs0, hr0⟩ := hslot_back j r' hs'
        rcases hr0 with rfl | ⟨_, rfl, rfl⟩
        · exact hRows.cold_mask_sound j r0 hs0
        · simpa [r2, ColdMaskSound, coldTx, coldRx, hclosed] using hRows.cold_mask_sound j r0 hs0
      live_no_reset := fun j r' hs' hne => by
        rcases (hslot_iff j r').1 hs' with ⟨rfl, rfl⟩ | ⟨_, hs0⟩
        · exact absurd rfl hne
        · exact hRows.live_no_reset j r' hs0 hne
      live_no_close_report := fun j r' hs' hne => by
        rcases (hslot_iff j r').1 hs' with ⟨rfl, rfl⟩ | ⟨_, hs0⟩
        · exact absurd rfl hne
        · exact hRows.live_no_close_report j r' hs0 hne
      est_fin_none := fun j r' hs' => by
        rcases (hslot_iff j r').1 hs' with ⟨rfl, rfl⟩ | ⟨_, hs0⟩
        · intro established; cases established
        · exact hRows.est_fin_none j r' hs0
      est_recv_fin := fun j r' hs' => by
        rcases (hslot_iff j r').1 hs' with ⟨rfl, rfl⟩ | ⟨_, hs0⟩
        · intro established; cases established
        · exact hRows.est_recv_fin j r' hs0
      rx_shift_eq := fun j r' hs' => by
        obtain ⟨r0, hs0, hr0⟩ := hslot_back j r' hs'
        rcases hr0 with rfl | ⟨_, rfl, rfl⟩ <;> exact hRows.rx_shift_eq j r0 hs0
      retrans_limits_wf := fun j r' hs' => by
        obtain ⟨r0, hs0, hr0⟩ := hslot_back j r' hs'
        rcases hr0 with rfl | ⟨_, rfl, rfl⟩ <;> exact hRows.retrans_limits_wf j r0 hs0
      syn_una_iss_sync := fun j r' hs' hft => by
        rcases (hslot_iff j r').1 hs' with ⟨rfl, rfl⟩ | ⟨_, hs0⟩
        · exact False.elim hft
        · exact hRows.syn_una_iss_sync j r' hs0 hft
      ts_offset_sync := fun j r' hs' hft => by
        rcases (hslot_iff j r').1 hs' with ⟨rfl, rfl⟩ | ⟨_, hs0⟩
        · exact False.elim hft
        · exact hRows.ts_offset_sync j r' hs0 hft
      receive_shift_sync := fun j r' hs' hft => by
        rcases (hslot_iff j r').1 hs' with ⟨rfl, rfl⟩ | ⟨_, hs0⟩
        · exact False.elim hft
        · exact hRows.receive_shift_sync j r' hs0 hft
      pre_sync_clean := fun j r' hs' => by
        obtain ⟨r0, hs0, hr0⟩ := hslot_back j r' hs'
        rcases hr0 with rfl | ⟨_, rfl, rfl⟩
        · exact hRows.pre_sync_clean j r0 hs0
        · have hpre := hRows.pre_sync_clean j r0 hs0
          simpa [r2, hclosed] using hpre
      send_max_le_buf := fun j r' hs' hft => by
        rcases (hslot_iff j r').1 hs' with ⟨rfl, rfl⟩ | ⟨_, hs0⟩
        · exact False.elim hft
        · exact hRows.send_max_le_buf j r' hs0 hft
      reopen_no_syn_data := fun nm' hnm' => by rw [hsame] at hnm'; exact hRows.reopen_no_syn_data nm' hnm'
      listen_start_clean := fun nm' hnm' => by rw [hsame] at hnm'; exact hRows.listen_start_clean nm' hnm'
      all_syns_ws := fun nm' hnm' => by rw [hsame] at hnm'; exact hRows.all_syns_ws nm' hnm'
      slot_wf := fun j r' hs' => by
        rcases (hslot_iff j r').1 hs' with ⟨rfl, rfl⟩ | ⟨_, hs0⟩
        · obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, hcl, _, _⟩ := hRows.slot_wf j row hslot'
          obtain ⟨_, htim, hcm⟩ := hcl hclosed
          refine { (hRows.slot_wf j row hslot') with
              closed := (fun _ => ⟨by simp [r2], htim, hcm⟩)
              listener := (fun hl => by cases hl)
              connected := (fun hf => False.elim hf) }
        · obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, hcl, hli, hft⟩ := hRows.slot_wf j r' hs0
          refine { (hRows.slot_wf j r' hs0) with
              listener := fun hl => ?_
              connected := fun hf => ?_ }
          · obtain ⟨a, inc, b, hm, c⟩ := hli hl; exact ⟨a, inc, b, rmi_same_host _ _ hsame hm, c⟩
          · obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18,
              a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29, inc, b, hm, c⟩ := hft hf
            exact ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18,
              a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29, inc, b, rmi_same_host _ _ hsame hm, c⟩
      closed_inc_ended := fun nm' hnm' inc hinc hno => by
        rw [hsame] at hnm'
        obtain ⟨he1, he2, he3⟩ := hRows.closed_inc_ended nm' hnm' inc hinc (fun ⟨j, r0, hs0, hst, hid, hm⟩ => by
          have hj_ne : j ≠ at_ := fun heq => by
            subst heq
            obtain ⟨_, _, _, hr0⟩ := hs0
            have hreq : r0 = row := Option.some.inj (ok_inj (hr0.symm.trans hrow_at))
            subst hreq; exact hst hclosed
          exact hno ⟨j, r0, (hslot_iff j r0).2 (Or.inr ⟨hj_ne, hs0⟩), hst, hid, rmi_same_host _ _ hsame hm⟩)
        exact ⟨he1, he2, fun hrec' =>
          let ⟨ha, hf⟩ := he3 (recoverable_back_of_own ⟨rfl, rfl⟩ rfl (by rw [← hci.clock_eq]; exact hclk_le) hrec')
          ⟨TcpLayerTopRecoverable.ackDeadlinesOkCalls_append_right ha,
           TcpLayerTopRecoverable.finishedAckOkCalls_append_right hf⟩⟩
      unique_tcb := fun i j r1 r2' hij hs1 hs2 hf1 hf2 => by
        rcases (hslot_iff i r1).1 hs1 with ⟨rfl, rfl⟩ | ⟨_, hs10⟩
        · exact False.elim hf1
        · rcases (hslot_iff j r2').1 hs2 with ⟨rfl, rfl⟩ | ⟨_, hs20⟩
          · exact False.elim hf2
          · exact hRows.unique_tcb i j r1 r2' hij hs10 hs20 hf1 hf2
      unique_listen := fun i j r1 r2' hij hs1 hs2 hl1 hl2 hp' => by
        rcases (hslot_iff i r1).1 hs1 with ⟨rfl, rfl⟩ | ⟨_, hs10⟩
        · cases hl1
        · rcases (hslot_iff j r2').1 hs2 with ⟨rfl, rfl⟩ | ⟨_, hs20⟩
          · cases hl2
          · exact hRows.unique_listen i j r1 r2' hij hs10 hs20 hl1 hl2 hp'
      reopen_saved_sync := fun j r' inc ha htw =>
        hRows.reopen_saved_sync j r' inc (hact_back j r' inc ha) htw }
  have hnb' : NotBeforeInv mem laws s' cs (l ++ [ev]) :=
    { rto_floor := fun j r' inc ha => hnb.rto_floor j r' inc (hact_back j r' inc ha)
      persist_floor := fun j r' inc ha => hnb.persist_floor j r' inc (hact_back j r' inc ha)
      persist_at_una := fun j r' inc ha =>
        (hnb.persist_at_una j r' inc (hact_back j r' inc ha)).clock_mono
          (by change s.clock.val ≤ s2.clock.val; rw [h2_clk, hs1_clk]; exact hclk_le)
      time_wait_exact := fun j r' inc ha => hnb.time_wait_exact j r' inc (hact_back j r' inc ha)
      time_wait_only := fun j r' hs' hne => by
        obtain ⟨r0, hs0, hr0⟩ := hslot_back j r' hs'
        rcases hr0 with rfl | ⟨_, rfl, rfl⟩
        · exact hnb.time_wait_only j r0 hs0 hne
        · exact hnb.time_wait_only j r0 hs0 (by rw [hclosed]; intro h0; cases h0)
      user_timeout_valid := fun j r' hs' hne => by
        obtain ⟨r0, hs0, hr0⟩ := hslot_back j r' hs'
        rcases hr0 with rfl | ⟨_, rfl, rfl⟩
        · exact hnb.user_timeout_valid j r0 hs0 hne
        · simpa [r2, hclosed, HasFourTuple] using hnb.user_timeout_valid j r0 hs0 hne
      idle_positive_and_eligible := fun j r' hs' hne => by
        obtain ⟨r0, hs0, hr0⟩ := hslot_back j r' hs'
        rcases hr0 with rfl | ⟨_, rfl, rfl⟩
        · exact hnb.idle_positive_and_eligible j r0 hs0 hne
        · simpa [r2, hclosed, IdleEligibleOrUserTimeoutActive] using hnb.idle_positive_and_eligible j r0 hs0 hne
      idle_deadlines_exact := fun j r' hs' => by
        obtain ⟨r0, hs0, hr0⟩ := hslot_back j r' hs'
        rcases hr0 with rfl | ⟨_, rfl, rfl⟩
        · exact hnb.idle_deadlines_exact j r0 hs0
        · simpa [KaOwedDue, r2, hclosed, TcpLayerTopInv.keepAliveDeadline, TcpLayerTopInv.userTimeoutDeadline] using
            hnb.idle_deadlines_exact j r0 hs0
      rtt_min_floor := fun j r' hs' => by
        obtain ⟨r0, hs0, hr0⟩ := hslot_back j r' hs'
        rcases hr0 with rfl | ⟨_, rfl, rfl⟩ <;> exact hnb.rtt_min_floor j r0 hs0
      timers_wake_eq := fun j r' hs' => by
        obtain ⟨r0, hs0, hr0⟩ := hslot_back j r' hs'
        rcases hr0 with rfl | ⟨_, rfl, rfl⟩ <;> exact hnb.timers_wake_eq j r0 hs0 }
  have hdue' : DueInv mem laws s' cs (l ++ [ev]) :=
    { owed_conn_replies := fun j r' inc ha => hdue.owed_conn_replies j r' inc (hact_back j r' inc ha)
      active_open_syn_due := fun j r' inc ha hss hnx =>
        (hdue.active_open_syn_due j r' inc (hact_back j r' inc ha) hss hnx).imp id
          (fun h => ⟨h.1, h.2.imp id (fun hf => by show seq.FAR.val ≤ s2.clock.val + _; rw [h2_clk, hs1_clk]; omega)⟩)
      ack_deadline_armed := fun j r' inc idx rx ha hrx hneed hnot => by
        obtain ⟨h1, h2, h3, hr⟩ := hdue.ack_deadline_armed j r' inc idx rx (hact_back j r' inc ha) hrx hneed hnot
        refine ⟨h1, h2, h3, ?_⟩
        rcases hr with ha1 | ⟨hb1, hb2, hdef | hclk⟩ | hc1
        · exact Or.inl ha1
        · exact Or.inr (Or.inl ⟨hb1, hb2, Or.inl (ackDeferredBelow_append_right hdef)⟩)
        · exact Or.inr (Or.inl ⟨hb1, hb2, Or.inr (by change rx.t + TcpProtoSpec.ackDelayMs ≤ s2.clock.val; rw [h2_clk, hs1_clk]; omega)⟩)
        · exact Or.inr (Or.inr hc1)
      unacked_rto_armed := fun j r' inc t0 ha ht0 => by
        obtain ⟨hlt, hr⟩ := hdue.unacked_rto_armed j r' inc t0 (hact_back j r' inc ha) ht0
        change r'.send.una.val < r'.send.max.val ∧
          (RowReadyOrDeferred r' ∨ r'.timers.retransmit ≠ seq.FAR ∨
            RtoProgressClock r' s2.clock)
        rw [h2_clk, hs1_clk]
        exact ⟨hlt, hr.imp id (fun h => h.imp id (fun bound => bound.clock_mono hclk_le))⟩
      unacked_retransmit_armed := fun j r' inc ha hlt => by
        have hr := hdue.unacked_retransmit_armed j r' inc (hact_back j r' inc ha) hlt
        change r'.timers.retransmit ≠ seq.FAR ∨ RtoProgressClock r' s2.clock ∨
          r'.state = .Listen
        rw [h2_clk, hs1_clk]
        exact hr.imp id (fun h => h.imp (fun bound => bound.clock_mono hclk_le) id)
      zwp_armed := fun j r' inc bb ha hpw hlen => by
        obtain ⟨hz1, hz2⟩ := hdue.zwp_armed j r' inc bb (hact_back j r' inc ha) hpw hlen
        change (r'.send.una = r'.send.next →
            RowReadyOrDeferred r' ∨ r'.timers.persist ≠ seq.FAR ∨
              (r'.send.una.val < r'.send.max.val ∧ r'.timers.retransmit ≠ seq.FAR) ∨
              RtoProgressClock r' s2.clock) ∧
          (r'.send.una.val < r'.send.next.val →
            RowReadyOrDeferred r' ∨ r'.timers.retransmit ≠ seq.FAR ∨
              RtoProgressClock r' s2.clock)
        rw [h2_clk, hs1_clk]
        exact ⟨fun he => (hz1 he).imp id (fun h => h.imp id (fun hz3 => hz3.imp id (fun bound => bound.clock_mono hclk_le))),
               fun hl => (hz2 hl).imp id (fun h => h.imp id (fun bound => bound.clock_mono hclk_le))⟩
      fin_queued_progress := fun j r' inc ha hfin =>
        (hdue.fin_queued_progress j r' inc (hact_back j r' inc ha) hfin).imp id
          (fun h => h.imp id (fun h2 => h2.imp id (fun hf => by
            change seq.FAR.val ≤ s2.clock.val + max 1000 r'.rtt.rto.val; rw [h2_clk, hs1_clk]; omega)))
      fin_queued_ready := fun j r' inc ha => hdue.fin_queued_ready j r' inc (hact_back j r' inc ha)
      unsent_progress := fun j r' inc ha hft hns hbuf huna =>
        (hdue.unsent_progress j r' inc (hact_back j r' inc ha) hft hns hbuf huna).imp id
          (fun h => h.imp id (fun hf => by
            change seq.FAR.val ≤ s2.clock.val + max 1000 r'.rtt.rto.val; rw [h2_clk, hs1_clk]; omega))
      pending_reset_tracked := fun j r' hs' hne => by
        rcases (hslot_iff j r').1 hs' with ⟨rfl, rfl⟩ | ⟨_, hs0⟩
        · exact absurd rfl hne
        · exact hdue.pending_reset_tracked j r' hs0 hne
      pending_report_pullable := fun j r' inc ha hnp => by
        change r'.reports.pending = true ∧ s2.reports_owed = true
        rw [h2_ro, hs1_ro]
        exact hdue.pending_report_pullable j r' inc (hact_back j r' inc ha) hnp }
  have hAt : (tcpHostForm config.receive_bytes key).At
      ((tcpHostForm config.receive_bytes key).clock l now) [ev] := by
    intro e he t' ht'
    simp only [List.mem_singleton] at he; subst he
    rw [← effNow_eq_clock now hci]; exact (Option.some.inj ht').symm
  have hOnTime : OnTime (tcpHostForm config.receive_bytes key) l [ev]
      ((tcpHostForm config.receive_bytes key).clock l now)
      ((tcpHostForm config.receive_bytes key).clock l now) := by
    rw [← effNow_eq_clock now hci]
    exact onTime_of_rel_same_host hci hClk' hQ' hR hRows hRows' hsame hclk_le
      (by change s2.clock.val ≤ (effNow s now).val; rw [h2_clk, hs1_clk]) hKept'.allowed.2.2.2.2.1
  refine ⟨s', [ev], hoffer, rfl, by change 0 < s2.owed_len.val; rw [h2_ol]; omega,
    by change s2.clock = _; rw [h2_clk, hs1_clk],
    by change s2.deferred_mask = _; rw [h2_dm, hs1_dm],
    by change s2.deferred_at = _; rw [h2_da, hs1_da],
    ⟨hKept', hClk', hQ', ⟨cs, hR', hRows', hnb', hdue'⟩,
    hsame.symm ▸ hRel.no_wire_close, hsame.symm ▸ hRel.no_rtt_cleared,
    hsame.symm ▸ hRel.open_first⟩, hAt, hOnTime, ?_⟩
  change Slice.index_usize ((owedLaw laws).view s2.owed) s2.owed_start = _
  rw [← ho1_eq]
  exact ho1

end OfferReset

/-! ## `Layer.emit` and `Layer.unsent` on `Prepared.Reset` -/

section EmitUnsentReset

variable {M Bf Rn Rw Ow Ls : Type} {mem : memory.Memory M Bf Rn Rw Ow Ls}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

private theorem encode_eq_of_fields (net : TcpProtoSpec.Network)
    (r seg : TcpProtoSpec.Segment)
    (hsp : r.header.srcPort = seg.header.srcPort)
    (hdp : r.header.dstPort = seg.header.dstPort)
    (hsq : r.header.seq = seg.header.seq)
    (hak : r.header.ack = seg.header.ack)
    (hfl : r.header.flags = seg.header.flags)
    (hwn : r.header.window = seg.header.window)
    (hur : r.header.urgent = seg.header.urgent)
    (hop : r.options = seg.options)
    (hdt : r.data = seg.data) :
    TcpProtoSpec.WireRoundTrip.encode net r = TcpProtoSpec.WireRoundTrip.encode net seg := by
  have hfr : ∀ c, TcpProtoSpec.WireRoundTrip.frame r c = TcpProtoSpec.WireRoundTrip.frame seg c := by
    intro c
    cases hr : r.header; cases hs : seg.header
    simp only [hr, hs] at hsp hdp hsq hak hfl hwn hur
    subst hsp hdp hsq hak hfl hwn hur
    simp only [TcpProtoSpec.WireRoundTrip.frame, hr, hs, hop]
  unfold TcpProtoSpec.WireRoundTrip.encode TcpProtoSpec.WireRoundTrip.checksumOf
    TcpProtoSpec.WireRoundTrip.raw
  rw [hfr 0, hop, hdt, hfr]

private theorem tcpToAddr_v4_be (x : U32) :
    tcpToAddr (fictionet_core.addresses.Address.V4 (core.num.U32.to_be_bytes x)) =
      AddressesRoutes.Address.v4 x.bv := by
  simp [tcpToAddr, AddressOctets.u32_from_to]

private theorem tcpToAddr_v6_be (x : U128) :
    tcpToAddr (fictionet_core.addresses.Address.V6 (core.num.U128.to_be_bytes x)) =
      AddressesRoutes.Address.v6 x.bv := by
  simp [tcpToAddr, AddressOctets.u128_from_to]

/-- Exact field projection of `send_of_owed o len` for any `len.val ≤ 4294967295`. -/
theorem send_of_owed_fields (o : Owed) (len : Usize) (hlen : len.val ≤ 4294967295)
    (rq : fictionet_interface_datagrams.IpSend U32 Unit)
    (h : send_of_owed o len = ok rq) :
    tcpToAddr rq.source = (match o.ends.network with
      | .V4 l _ => AddressesRoutes.Address.v4 l.bv
      | .V6 l _ => AddressesRoutes.Address.v6 l.bv) ∧
    tcpToAddr rq.destination = (match o.ends.network with
      | .V4 _ r => AddressesRoutes.Address.v4 r.bv
      | .V6 _ r => AddressesRoutes.Address.v6 r.bv) ∧
    rq.protocol = 6#u8 ∧
    rq.tos = o.tos ∧
    rq.hop_limit = o.hop_limit ∧
    rq.dont_fragment = true ∧
    rq.payload.val = len.val := by
  unfold send_of_owed send_of_with at h
  have hlen_ok : ∃ len32 : U32,
      fictionet_interface_datagrams.length len = ok len32 ∧ len32.val = len.val := by
    unfold fictionet_interface_datagrams.length
    simp only [lift, bind_ok]
    have h32 : core.num.U32.MAX.val = 4294967295 := rfl
    have hlt_u32 : core.num.U32.MAX.val < 2 ^ UScalarTy.Usize.numBits := by
      rw [h32]; change 4294967295 < 2 ^ System.Platform.numBits
      rcases System.Platform.numBits_eq with e | e <;> rw [e] <;> decide
    have hmax : (UScalar.cast UScalarTy.Usize core.num.U32.MAX).val = 4294967295 := by
      rw [UScalar.cast_val_eq, Nat.mod_eq_of_lt hlt_u32, h32]
    split
    · exfalso; rename_i hlt
      have hgt : (UScalar.cast UScalarTy.Usize core.num.U32.MAX).val < len.val := hlt
      omega
    · refine ⟨UScalar.cast UScalarTy.U32 len, rfl, ?_⟩
      rw [UScalar.cast_val_eq]
      exact Nat.mod_eq_of_lt (by change len.val < 2 ^ 32; omega)
  obtain ⟨len32, hlen32, hlen32_v⟩ := hlen_ok
  cases hn : o.ends.network with
  | V4 l r =>
    rw [hn, TcpLayerHost.addresses_of_v4, bind_ok] at h
    simp only [uncurry_apply_pair, hlen32, bind_ok] at h
    obtain rfl := ok_inj h
    exact ⟨tcpToAddr_v4_be l, tcpToAddr_v4_be r, by unfold PROTOCOL; rfl, rfl, rfl, rfl, hlen32_v⟩
  | V6 l r =>
    rw [hn, TcpLayerHost.addresses_of_v6, bind_ok] at h
    simp only [uncurry_apply_pair, hlen32, bind_ok] at h
    obtain rfl := ok_inj h
    exact ⟨tcpToAddr_v6_be l, tcpToAddr_v6_be r, by unfold PROTOCOL; rfl, rfl, rfl, rfl, hlen32_v⟩

private def popDeferredAt (s : Tcp M Bf Rn Rw Ow Ls) : U64 :=
  if (s.deferred_mask &&& ~~~DEFERRED_OWED) = 0#u8 then seq.FAR else s.deferred_at

private theorem take_owed_exact (s : Tcp M Bf Rn Rw Ow Ls)
    (hstart : s.owed_start.val < ((owedLaw laws).view s.owed).length)
    (_hlen : s.owed_len.val ≤ ((owedLaw laws).view s.owed).length)
    (hpos : 0 < s.owed_len.val) :
    let cap := ((owedLaw laws).view s.owed).length
    ∃ o a d,
      Tcp.take_owed mem s =
        ok (o, { s with owed_start := a, owed_len := d,
                        deferred_mask := s.deferred_mask &&& ~~~DEFERRED_OWED,
                        deferred_at := popDeferredAt s }) ∧
      o = ((owedLaw laws).view s.owed).val[s.owed_start.val]'hstart ∧
      a.val = (s.owed_start.val + 1) % cap ∧
      d.val = s.owed_len.val - 1 ∧
      a.val < cap := by
  set cap := ((owedLaw laws).view s.owed).length
  obtain ⟨o, ho, hov⟩ := ok_of_spec (Slice.index_usize_spec ((owedLaw laws).view s.owed) s.owed_start hstart)
  have hlen_places : (Slice.len ((owedLaw laws).view s.owed)).val = cap := Slice.len_val _
  have h1 : s.owed_start.val + (1#usize).val ≤ UScalar.max .Usize := by
    have hc := (Slice.len ((owedLaw laws).view s.owed)).hBounds
    have h1v : (1#usize : Usize).val = 1 := rfl
    simp only [UScalar.max]; omega
  obtain ⟨i, hi, hiv⟩ := ok_of_spec (UScalar.add_spec (x := s.owed_start) (y := 1#usize) h1)
  have hiv' : i.val = s.owed_start.val + 1 := by simpa using hiv
  obtain ⟨d, hd, hdv⟩ := ok_of_spec (UScalar.sub_spec (x := s.owed_len) (y := 1#usize) (by simp; omega))
  have hdv' : d.val = s.owed_len.val - 1 := by simpa using hdv.1
  have ha_ex : ∃ a : Usize,
      after s.owed_start (Slice.len ((owedLaw laws).view s.owed)) = ok a ∧
      a.val = (s.owed_start.val + 1) % cap ∧ a.val < cap := by
    unfold after
    rw [hi, bind_ok]
    by_cases hlt : i < Slice.len ((owedLaw laws).view s.owed)
    · have hltv : i.val < cap := by rw [← hlen_places]; exact hlt
      refine ⟨i, by simp only [hlt, ↓reduceIte], ?_, hltv⟩
      rw [hiv', Nat.mod_eq_of_lt (by omega)]
    · have hgev : cap ≤ i.val := by
        have : ¬ i.val < (Slice.len ((owedLaw laws).view s.owed)).val := hlt; omega
      have heq : s.owed_start.val + 1 = cap := by omega
      refine ⟨0#usize, by simp only [hlt, ↓reduceIte], ?_, by simp; omega⟩
      rw [heq, Nat.mod_self]; rfl
  obtain ⟨a, ha, hav, halt⟩ := ha_ex
  refine ⟨o, a, d, ?_, hov, hav, hdv', halt⟩
  unfold Tcp.take_owed popDeferredAt
  rw [(owedLaw laws).as_ref, bind_ok, ho, bind_ok]
  dsimp only
  rw [ha, bind_ok, hd, bind_ok]
  simp only [lift, bind_ok]
  split <;> rfl

private theorem write_reset_exact (s : Tcp M Bf Rn Rw Ow Ls) (out : Slice U8)
    (hstart : s.owed_start.val < ((owedLaw laws).view s.owed).length)
    (hlen : s.owed_len.val ≤ ((owedLaw laws).view s.owed).length)
    (hpos : 0 < s.owed_len.val)
    (hout : out.length =
      if (((owedLaw laws).view s.owed).val[s.owed_start.val]'hstart).ts_present then 32 else 20) :
    let cap := ((owedLaw laws).view s.owed).length
    let o := ((owedLaw laws).view s.owed).val[s.owed_start.val]'hstart
    let net := match o.ends.network with
      | .V4 l r => TcpProtoSpec.Network.ipv4 l.bv r.bv
      | .V6 l r => TcpProtoSpec.Network.ipv6 l.bv r.bv
    ∃ (a d : Usize) (out' : Slice U8) (r : TcpProtoSpec.Segment),
      Tcp.write_reset mem s out =
        ok ({ s with owed_start := a, owed_len := d,
                     deferred_mask := s.deferred_mask &&& ~~~DEFERRED_OWED,
                     deferred_at := popDeferredAt s }, out') ∧
      a.val = (s.owed_start.val + 1) % cap ∧
      d.val = s.owed_len.val - 1 ∧
      a.val < cap ∧
      out'.length = (if o.ts_present then 32 else 20) ∧
      tcpOcts out'.val = TcpProtoSpec.WireRoundTrip.encode net r ∧
      r.header.srcPort = UInt16.ofNat o.ends.local_port.val ∧
      r.header.dstPort = UInt16.ofNat o.ends.remote_port.val ∧
      r.header.seq = UInt32.ofNat o.seq.val ∧
      r.header.ack = UInt32.ofNat o.ack.val ∧
      r.header.flags = TcpProtoSpec.Flags.ofNat o.flags.val ∧
      r.header.window = 0 ∧
      r.header.urgent = 0 ∧
      r.options = (if o.ts_present then
        [TcpProtoSpec.TcpOption.timestamps (UInt32.ofNat o.ts_val.val) (UInt32.ofNat o.ts_ecr.val)]
      else []) ∧
      r.data = [] := by
  obtain ⟨o, a, d, htake, ho, hav, hdv, halt⟩ := take_owed_exact (mem := mem) (laws := laws) s hstart hlen hpos
  obtain ⟨ab, hab⟩ : ∃ ab, fictionet_proto_tcp.segment.Summary.absent = ok ab := ⟨_, rfl⟩
  have hab_fields : ab.mss = none ∧ ab.window_scale = none ∧ ab.timestamps = none ∧
      ab.sack_permitted = .No ∧ ab.sack_len.val = 0 := by
    unfold fictionet_proto_tcp.segment.Summary.absent at hab
    obtain rfl := ok_inj hab; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  have hemp : List.map (fun b : U8 => UInt8.ofNat b.val) ((Std.Array.empty U8).to_slice).val =
      TcpProtoSpec.WireRoundTrip.optionBytes [] := by
    simp [Std.Array.empty, TcpProtoSpec.WireRoundTrip.optionBytes]
  have hfix : (fictionet_proto_tcp.segment.FIXED_LEN : Usize).val = 20 := by
    simp [fictionet_proto_tcp.segment.FIXED_LEN]
  rw [← ho] at hout ⊢
  cases hts : o.ts_present with
  | false =>
    simp only [hts, Bool.false_eq_true, ↓reduceIte] at hout ⊢
    let outgoing : fictionet_proto_tcp.segment.Outgoing :=
      { source_port := o.ends.local_port,
        destination_port := o.ends.remote_port,
        sequence := o.seq,
        acknowledgment := o.ack,
        flags := o.flags,
        window := 0#u16,
        urgent := 0#u16,
        options := ab }
    obtain ⟨⟨b, out'⟩, hw, hm⟩ := TcpSegmentRfc.write_rfc o.ends.network outgoing
      (Std.Array.empty U8).to_slice fictionet_proto_tcp.segment.FIXED_LEN out [] hemp
      (fun _ hx => by simp at hx)
    have hdrop : out.val.drop 20 = [] := by
      rw [List.drop_eq_nil_iff]; exact Nat.le_of_eq hout
    cases b with
    | false =>
      exfalso
      simp only [outgoing, hab_fields.1, hab_fields.2.1, hab_fields.2.2.1, hab_fields.2.2.2.1,
        hab_fields.2.2.2.2, hfix, hdrop, List.nil_append, List.map_nil, List.length_nil,
        Nat.lt_irrefl, ↓reduceIte] at hm
      apply hm.2
      refine ⟨by omega, by omega, ⟨fun _ hx => by simp at hx, by decide⟩, by decide, ?_⟩
      cases o.ends.network <;>
        simp [TcpProtoSpec.fixedHeaderLen, TcpProtoSpec.WireRoundTrip.optionAreaOf,
          TcpProtoSpec.WireRoundTrip.optionBytes, TcpProtoSpec.maxSegmentLen]
    | true =>
      simp only [outgoing, hab_fields.1, hab_fields.2.1, hab_fields.2.2.1, hab_fields.2.2.2.1,
        hab_fields.2.2.2.2, hfix, hdrop, List.nil_append, List.map_nil, Nat.lt_irrefl,
        ↓reduceIte] at hm
      obtain ⟨-, henc_eq, _⟩ := hm
      have hwr : Tcp.write_reset mem s out =
          ok ({ s with owed_start := a, owed_len := d,
                       deferred_mask := s.deferred_mask &&& ~~~DEFERRED_OWED,
                       deferred_at := popDeferredAt s }, out') := by
        unfold Tcp.write_reset
        simp [htake, hab, hts, lift, hw, outgoing]
      have hlen' : out'.length = 20 := by
        have h1 : (tcpOcts out'.val).length = out'.length := by simp [tcpOcts, Slice.length]
        rw [← h1]
        change (List.map (fun b : U8 => UInt8.ofNat b.val) out'.val).length = 20
        rw [henc_eq]
        simp [TcpProtoSpec.WireRoundTrip.encode, TcpProtoSpec.WireRoundTrip.frame,
          TcpProtoSpec.WireRoundTrip.headerBytes, TcpProtoSpec.WireRoundTrip.optionAreaOf,
          TcpProtoSpec.WireRoundTrip.optionBytes, hdrop]
      exact ⟨a, d, out', _, hwr, hav, hdv, halt, hlen', henc_eq, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | true =>
    simp only [hts, ↓reduceIte] at hout ⊢
    let ab_ts : fictionet_proto_tcp.segment.Summary :=
      { ab with timestamps := some { value := o.ts_val, echo := o.ts_ecr } }
    let outgoing : fictionet_proto_tcp.segment.Outgoing :=
      { source_port := o.ends.local_port,
        destination_port := o.ends.remote_port,
        sequence := o.seq,
        acknowledgment := o.ack,
        flags := o.flags,
        window := 0#u16,
        urgent := 0#u16,
        options := ab_ts }
    have hadd32 : fictionet_proto_tcp.segment.FIXED_LEN + 12#usize = ok 32#usize := by
      obtain ⟨z, hz, hzv⟩ := ok_of_spec (UScalar.add_spec (x := fictionet_proto_tcp.segment.FIXED_LEN) (y := 12#usize)
        (by rw [hfix]; scalar_tac))
      rw [hz]; apply congrArg ok; apply UScalar.eq_of_val_eq
      have h12 : (12#usize).val = 12 := rfl
      have h32 : (32#usize).val = 32 := rfl
      omega
    have h32v : (32#usize).val = 32 := rfl
    obtain ⟨⟨b, out'⟩, hw, hm⟩ := TcpSegmentRfc.write_rfc o.ends.network outgoing
      (Std.Array.empty U8).to_slice 32#usize out [] hemp
      (fun _ hx => by simp at hx)
    have hdrop : out.val.drop 32 = [] := by
      rw [List.drop_eq_nil_iff]; exact Nat.le_of_eq hout
    have hts_opt_len : (TcpProtoSpec.WireRoundTrip.optionAreaOf
        [TcpProtoSpec.TcpOption.timestamps (UInt32.ofNat o.ts_val.val) (UInt32.ofNat o.ts_ecr.val)]).length = 12 := by
      simp [TcpProtoSpec.WireRoundTrip.optionAreaOf, TcpProtoSpec.WireRoundTrip.optionBytes,
        TcpProtoSpec.WireRoundTrip.encodeOption, TcpProtoSpec.WireRoundTrip.be4]
    cases b with
    | false =>
      exfalso
      simp only [outgoing, ab_ts, hab_fields.1, hab_fields.2.1, hab_fields.2.2.2.1,
        hab_fields.2.2.2.2, h32v, hdrop, List.nil_append, List.append_nil, List.map_nil, List.length_nil,
        Nat.lt_irrefl, ↓reduceIte] at hm
      apply hm.2
      refine ⟨by omega, by omega, ⟨fun x hx => by simp at hx; subst hx; trivial, ?_⟩, ?_, ?_⟩
      · rw [hts_opt_len]; decide
      · simp [TcpProtoSpec.fixedHeaderLen, hts_opt_len]
      · cases o.ends.network <;>
          simp [TcpProtoSpec.fixedHeaderLen, hts_opt_len, TcpProtoSpec.maxSegmentLen]
    | true =>
      simp only [outgoing, ab_ts, hab_fields.1, hab_fields.2.1, hab_fields.2.2.2.1,
        hab_fields.2.2.2.2, h32v, hdrop, List.nil_append, List.append_nil, List.map_nil, Nat.lt_irrefl,
        ↓reduceIte] at hm
      obtain ⟨-, henc_eq, _⟩ := hm
      have hwr : Tcp.write_reset mem s out =
          ok ({ s with owed_start := a, owed_len := d,
                       deferred_mask := s.deferred_mask &&& ~~~DEFERRED_OWED,
                       deferred_at := popDeferredAt s }, out') := by
        unfold Tcp.write_reset
        simp [htake, hab, hts, hadd32, lift, hw, outgoing, ab_ts]
      have hlen' : out'.length = 32 := by
        have h1 : (tcpOcts out'.val).length = out'.length := by simp [tcpOcts, Slice.length]
        rw [← h1]
        change (List.map (fun b : U8 => UInt8.ofNat b.val) out'.val).length = 32
        rw [henc_eq]
        simp [TcpProtoSpec.WireRoundTrip.encode, TcpProtoSpec.WireRoundTrip.frame,
          TcpProtoSpec.WireRoundTrip.headerBytes, hts_opt_len, hdrop]
      exact ⟨a, d, out', _, hwr, hav, hdv, halt, hlen', henc_eq, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem mask_clear_owed_bits (m : U8)
    (h : (m &&& ~~~(DEFERRED_ROWS ||| DEFERRED_OWED)) = 0#u8) :
    ((m &&& ~~~DEFERRED_OWED) &&& ~~~(DEFERRED_ROWS ||| DEFERRED_OWED)) = 0#u8 := by
  apply UScalar.eq_of_val_eq
  have hm : (m &&& ~~~(DEFERRED_ROWS ||| DEFERRED_OWED)).bv = 0#8 := by rw [h]; rfl
  have hbv : ((m &&& ~~~DEFERRED_OWED) &&& ~~~(DEFERRED_ROWS ||| DEFERRED_OWED)).bv = 0#8 := by
    apply BitVec.eq_of_getElem_eq
    intro i hi
    have hmi := congrArg (fun x : BitVec 8 => x[i]) hm
    simp only [UScalar.bv_and, UScalar.bv_not, UScalar.bv_or,
      BitVec.getElem_and, BitVec.getElem_not, BitVec.getElem_or, BitVec.getElem_zero] at hmi ⊢
    cases hm1 : m.bv[i] <;> cases hr1 : DEFERRED_ROWS.bv[i] <;> cases ho1 : DEFERRED_OWED.bv[i] <;>
      simp [hm1, hr1, ho1] at hmi ⊢
  exact congrArg BitVec.toNat hbv

private theorem mask_clear_owed_and_owed_zero (m : U8) :
    ((m &&& ~~~DEFERRED_OWED) &&& DEFERRED_OWED) = 0#u8 := by
  apply UScalar.eq_of_val_eq
  have hbv : ((m &&& ~~~DEFERRED_OWED) &&& DEFERRED_OWED).bv = 0#8 := by
    rw [UScalar.bv_and, UScalar.bv_and, UScalar.bv_not, BitVec.and_assoc, BitVec.not_and_self]
    simp
  exact congrArg BitVec.toNat hbv

private theorem mask_clear_owed_preserves_rows (m : U8) :
    ((m &&& ~~~DEFERRED_OWED) &&& DEFERRED_ROWS) = (m &&& DEFERRED_ROWS) := by
  apply UScalar.eq_of_val_eq
  have h1 : (~~~DEFERRED_OWED.bv) &&& DEFERRED_ROWS.bv = DEFERRED_ROWS.bv := by
    unfold DEFERRED_OWED DEFERRED_ROWS; decide
  have hbv : ((m &&& ~~~DEFERRED_OWED) &&& DEFERRED_ROWS).bv = (m &&& DEFERRED_ROWS).bv := by
    rw [UScalar.bv_and, UScalar.bv_and, UScalar.bv_and, UScalar.bv_not, BitVec.and_assoc, h1]
  exact congrArg BitVec.toNat hbv

private theorem mod_shift_succ (start k cap : Nat) (_hcap : 0 < cap) :
    ((start + 1) % cap + k) % cap = (start + (k + 1)) % cap := by
  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  congr 1; omega

/-- Shared state/invariant builder for popping the front owed reset (`emit` or `unsent`). -/
private theorem pop_owed_rel_core
    {s : Tcp M Bf Rn Rw Ow Ls} {l : List (CallsEv Msg)} {h h' : List LayerEv}
    (now : U64) (a d : Usize) (ev : CallsEv Msg)
    (ost : OwedState) (entry : QueuedReply) (rest : List QueuedReply)
    (hRel : TcpTopRel mem laws config key s l h)
    (hpos : 0 < s.owed_len.val)
    (hav : a.val = (s.owed_start.val + 1) % ((owedLaw laws).view s.owed).length)
    (hdv : d.val = s.owed_len.val - 1)
    (halt : a.val < ((owedLaw laws).view s.owed).length)
    (host_eq : owedState l = some ost)
    (hrep_eq : ost.replies = entry :: rest)
    (host_step : owedStep ost ev = some { ost with replies := rest })
    (hev_time : ev.time = some (effNow s now).val)
    (hev_host : toHostLog [ev] = [])
    (hev_rep : ∀ prs, reportsStep prs ev = some prs)
    (hKept' : Kept (tcpHostForm config.receive_bytes key) tcpReading (l ++ [ev]) h')
    (hrec_back : (tcpHostForm config.receive_bytes key).Recoverable (l ++ [ev])
      ((tcpHostForm config.receive_bytes key).latest (l ++ [ev])) →
      (tcpHostForm config.receive_bytes key).Recoverable l
        ((tcpHostForm config.receive_bytes key).latest l)) :
    let s'' : Tcp M Bf Rn Rw Ow Ls :=
      { stepped s now with
        owed_start := a, owed_len := d,
        deferred_mask := s.deferred_mask &&& ~~~DEFERRED_OWED,
        deferred_at := popDeferredAt s,
        prepared := Prepared.Nothing }
    TcpTopRel mem laws config key s'' (l ++ [ev]) h' ∧
    (tcpHostForm config.receive_bytes key).At ((tcpHostForm config.receive_bytes key).clock l now) [ev] ∧
    OnTime (tcpHostForm config.receive_bytes key) l [ev]
      ((tcpHostForm config.receive_bytes key).clock l now)
      ((tcpHostForm config.receive_bytes key).clock l now) := by
  dsimp only
  obtain ⟨cs, hR, hRows, hnb, hdue⟩ := hRel.witness
  have hci := hRel.clock_inv
  have hq := hRel.host_queue
  let s1 := stepped s now
  let s'' : Tcp M Bf Rn Rw Ow Ls :=
    { s1 with
      owed_start := a, owed_len := d,
      deferred_mask := s.deferred_mask &&& ~~~DEFERRED_OWED,
      deferred_at := popDeferredAt s,
      prepared := Prepared.Nothing }
  have hs1_rows : s1.rows = s.rows := by unfold s1 stepped; split <;> rfl
  have hs1_clk : s1.clock = effNow s now := stepped_clock s now
  have hs1_ow : s1.owed = s.owed := by unfold s1 stepped; split <;> rfl
  have hs1_da : s1.deferred_at = s.deferred_at := by unfold s1 stepped; split <;> rfl
  have hs1_ro : s1.reports_owed = s.reports_owed := by unfold s1 stepped; split <;> rfl
  have hs1_ao : s1.advice_owed = s.advice_owed := by unfold s1 stepped; split <;> rfl
  have hs1_key : s1.key = s.key := by unfold s1 stepped; split <;> rfl
  have hs1_turn : s1.turn = s.turn := by unfold s1 stepped; split <;> rfl
  have hclk_le : s.clock.val ≤ (effNow s now).val := by rw [effNow_val]; exact Nat.le_max_right _ _
  have hsame : toHostLog (l ++ [ev]) = toHostLog l := by rw [toHostLog_append, hev_host, List.append_nil]
  have hnd : NonDecreasing (l ++ [ev]) :=
    nonDecreasing_append_singleton hci.non_decreasing
      (fun e he ta hta => le_trans (calls_time_le_clock hci e he ta hta) hclk_le) hev_time
  obtain ⟨ost0, host0, host_len, host_rep, host_nd, host_ab1, host_ab2⟩ := hq.owed_match
  rw [host_eq] at host0; obtain rfl := Option.some.inj host0
  have host' : owedState (l ++ [ev]) = some { ost with replies := rest } := by
    unfold owedState at host_eq ⊢
    rw [owedFrom_append, host_eq]
    simp only [Option.bind_some, owedFrom, host_step]
  obtain ⟨prs, hprs, hprs_rest⟩ := hq.pending_reports_match
  have hprs' : pendingReports (l ++ [ev]) = some prs := by
    unfold pendingReports at hprs ⊢
    rw [pendingReportsFrom_append, hprs]
    simp only [Option.bind_some, pendingReportsFrom, hev_rep prs]
  have hClk' : ClockInv mem laws config.receive_bytes key s'' (l ++ [ev]) :=
    { key_eq := by change s1.key = key; rw [hs1_key]; exact hci.key_eq
      non_decreasing := hnd
      clock_eq := by
        change s1.clock.val = (tcpHostForm config.receive_bytes key).latest (l ++ [ev])
        rw [hs1_clk, latest_append, latest_singleton _ _ (effNow s now).val hev_time, ← hci.clock_eq]
        omega
      host_time_le := fun e he ta hta => by
        rw [hsame] at he
        change ta ≤ s1.clock.val; rw [hs1_clk]
        exact le_trans (hci.host_time_le e he ta hta) hclk_le
      owed_cap_pos := by change 0 < ((owedLaw laws).view s1.owed).length; rw [hs1_ow]; exact hci.owed_cap_pos
      owed_cap_ok := by change ((owedLaw laws).view s1.owed).length ≤ _; rw [hs1_ow]; exact hci.owed_cap_ok
      owed_len_le := by change d.val ≤ ((owedLaw laws).view s1.owed).length; rw [hs1_ow, hdv]; have := hci.owed_len_le; omega
      owed_start_lt := by change a.val < ((owedLaw laws).view s1.owed).length; rw [hs1_ow]; exact halt
      turn_bound := fun n hn hpos' => by
        change mem.fictionet_corelayerRowsSelf_RowsConnInst.count s1.rows = ok n at hn
        rw [hs1_rows] at hn
        change s1.turn.val < n.val; rw [hs1_turn]
        exact hci.turn_bound n hn hpos'
      deferred_clock := fun hne => by
        change (s.deferred_mask &&& ~~~DEFERRED_OWED) ≠ 0#u8 at hne
        have hdm_ne : s.deferred_mask ≠ 0#u8 := fun h0 => by
          apply hne; rw [h0]; apply UScalar.eq_of_val_eq; rw [UScalar.val_and]; simp
        change (popDeferredAt s).val ≤ s1.clock.val
        unfold popDeferredAt; simp only [hne, ↓reduceIte]; rw [hs1_clk]
        exact le_trans (hci.deferred_clock hdm_ne) hclk_le
      row_now_le := fun j r' hs' => by
        have hs0 : SlotSome mem s j r' := by unfold SlotSome at hs' ⊢; change _ at hs'; rwa [hs1_rows] at hs'
        change r'.now.val ≤ s1.clock.val; rw [hs1_clk]
        exact le_trans (hci.row_now_le j r' hs0) hclk_le
      row_ecn_hold_clock := fun j r' hs' => by
        have hs0 : SlotSome mem s j r' := by unfold SlotSome at hs' ⊢; change _ at hs'; rwa [hs1_rows] at hs'
        change EcnHoldClock r' s1.clock
        rw [hs1_clk]
        exact (hci.row_ecn_hold_clock j r' hs0).clock_mono hclk_le
      row_fresh_isn := fun j r' hs' => by
        have hs0 : SlotSome mem s j r' := by unfold SlotSome at hs' ⊢; change _ at hs'; rwa [hs1_rows] at hs'
        change FreshIsnClock _ r' s1.clock
        rw [hs1_clk]
        exact (hci.row_fresh_isn j r' hs0).clock_mono hclk_le }
  have hslot_eq : s''.rows = s.rows := hs1_rows
  have hQ' : HostQueueInv mem laws s'' (l ++ [ev]) :=
    { owed_match := by
        refine ⟨{ ost with replies := rest }, host', ?_, ?_, host_nd, ?_, ?_⟩
        · change rest.length = d.val
          rw [hrep_eq, List.length_cons] at host_len; omega
        · intro k hk
          change k < d.val at hk
          change ∃ item ent,
            ((owedLaw laws).view s1.owed).val[(a.val + k) % ((owedLaw laws).view s1.owed).length]? = some item ∧
            rest[k]? = some ent ∧ OwedItemMatches item ent
          rw [hs1_ow, hav, mod_shift_succ _ _ _ hci.owed_cap_pos]
          obtain ⟨item, ent, hitem, hent, hm⟩ := host_rep (k + 1) (by omega)
          rw [hrep_eq] at hent
          exact ⟨item, ent, hitem, hent, hm⟩
        · intro nm' ent hmem
          obtain ⟨j, r0, e', sq', tos', hop', ts_p', ts_v', ts_e', hs0, hid, hrs0, hm⟩ := host_ab1 nm' ent hmem
          exact ⟨j, r0, e', sq', tos', hop', ts_p', ts_v', ts_e',
            by unfold SlotSome at hs0 ⊢; rwa [hslot_eq], hid, hrs0, hm⟩
        · intro j r' e' sq' tos' hop' ts_p' ts_v' ts_e' hs' hrs'
          have hs0 : SlotSome mem s j r' := by unfold SlotSome at hs' ⊢; rwa [hslot_eq] at hs'
          exact host_ab2 j r' e' sq' tos' hop' ts_p' ts_v' ts_e' hs0 hrs'
      deferred_rows_sync := fun ⟨j, r', hs', hst, hbit⟩ => by
        have hs0 : SlotSome mem s j r' := by unfold SlotSome at hs' ⊢; rwa [hslot_eq] at hs'
        change ((s.deferred_mask &&& ~~~DEFERRED_OWED) &&& DEFERRED_ROWS) ≠ 0#u8
        rw [mask_clear_owed_preserves_rows]
        exact hq.deferred_rows_sync ⟨j, r', hs0, hst, hbit⟩
      deferred_row_logged := fun j r' hs' hst hbit => by
        have hs0 : SlotSome mem s j r' := by unfold SlotSome at hs' ⊢; rwa [hslot_eq] at hs'
        have hrows_ne : ((s.deferred_mask &&& ~~~DEFERRED_OWED) &&& DEFERRED_ROWS) ≠ 0#u8 := by
          rw [mask_clear_owed_preserves_rows]
          exact hq.deferred_rows_sync ⟨j, r', hs0, hst, hbit⟩
        have hdm_ne : (s.deferred_mask &&& ~~~DEFERRED_OWED) ≠ 0#u8 := fun h0 => by
          apply hrows_ne; rw [h0]; apply UScalar.eq_of_val_eq; rw [UScalar.val_and]; simp
        change CallsEv.deferred (popDeferredAt s).val (slotRecordId j r') ∈ l ++ [ev]
        unfold popDeferredAt; simp only [hdm_ne, ↓reduceIte]
        exact List.mem_append_left _ (hq.deferred_row_logged j r' hs0 hst hbit)
      deferred_tw_live := fun j r' hs' hst hbit => by
        have hs0 : SlotSome mem s j r' := by unfold SlotSome at hs' ⊢; rwa [hslot_eq] at hs'
        have hrows_ne : ((s.deferred_mask &&& ~~~DEFERRED_OWED) &&& DEFERRED_ROWS) ≠ 0#u8 := by
          rw [mask_clear_owed_preserves_rows]
          exact hq.deferred_rows_sync ⟨j, r', hs0, hst, hbit⟩
        have hdm_ne : (s.deferred_mask &&& ~~~DEFERRED_OWED) ≠ 0#u8 := fun h0 => by
          apply hrows_ne; rw [h0]; apply UScalar.eq_of_val_eq; rw [UScalar.val_and]; simp
        change TcpLayerTopInv.DeferredTwLive (popDeferredAt s) r'
        unfold popDeferredAt; simp only [hdm_ne, ↓reduceIte]
        deferred_tw (hq.deferred_tw_live j r' hs0 hst hbit)
      deferred_owed_imp := fun hne => absurd (mask_clear_owed_and_owed_zero s.deferred_mask) hne
      deferred_mask_bits := mask_clear_owed_bits s.deferred_mask hq.deferred_mask_bits
      deferred_at_far := fun h0 => by
        change (s.deferred_mask &&& ~~~DEFERRED_OWED) = 0#u8 at h0
        change popDeferredAt s = seq.FAR
        unfold popDeferredAt; simp only [h0, ↓reduceIte]
      reports_owed_sound := fun hr j r' hs' => by
        have hs0 : SlotSome mem s j r' := by unfold SlotSome at hs' ⊢; rwa [hslot_eq] at hs'
        change s1.reports_owed = false at hr; rw [hs1_ro] at hr
        exact hq.reports_owed_sound hr j r' hs0
      advice_owed_sound := fun ha j r' hs' => by
        have hs0 : SlotSome mem s j r' := by unfold SlotSome at hs' ⊢; rwa [hslot_eq] at hs'
        change s1.advice_owed = false at ha; rw [hs1_ao] at ha
        exact hq.advice_owed_sound ha j r' hs0
      pending_reports_match := by
        obtain ⟨hndp, hp2, hp3⟩ := hprs_rest
        refine ⟨prs, hprs', hndp, fun j r' hs' => by
            have hs0 : SlotSome mem s j r' := by unfold SlotSome at hs' ⊢; rwa [hslot_eq] at hs'
            exact hp2 j r' hs0,
          fun nm' r => by
            rw [hp3 nm' r]
            constructor
            · rintro ⟨j, r0, hs0, hid, hr⟩
              exact ⟨j, r0, by unfold SlotSome at hs0 ⊢; rwa [hslot_eq], hid, hr⟩
            · rintro ⟨j, r', hs', hid, hr⟩
              have hs0 : SlotSome mem s j r' := by unfold SlotSome at hs' ⊢; rwa [hslot_eq] at hs'
              exact ⟨j, r', hs0, hid, hr⟩⟩ }
  have hR' : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig
      (toHostLog (l ++ [ev])) cs := by rw [hsame]; exact hR
  have hRows' := rowsInv_same_host_same_rows (s := s) (s' := s'') hslot_eq hsame hrec_back hRows
  have hnb' := notBeforeInv_same_host_same_rows (s := s) (s' := s'') hslot_eq
    (by change s.clock.val ≤ s1.clock.val; rw [hs1_clk]; exact hclk_le) hsame hnb
  have hdue' := dueInv_same_host_same_rows (s := s) (s' := s'') hslot_eq
    (by change s.clock.val ≤ s1.clock.val; rw [hs1_clk]; exact hclk_le) hs1_ro hsame hdue
  have hAt : (tcpHostForm config.receive_bytes key).At
      ((tcpHostForm config.receive_bytes key).clock l now) [ev] := by
    intro e he t' ht'
    simp only [List.mem_singleton] at he; subst he
    rw [← effNow_eq_clock now hci]; exact (Option.some.inj (hev_time.symm.trans ht')).symm
  have hOnTime : OnTime (tcpHostForm config.receive_bytes key) l [ev]
      ((tcpHostForm config.receive_bytes key).clock l now)
      ((tcpHostForm config.receive_bytes key).clock l now) := by
    rw [← effNow_eq_clock now hci]
    exact onTime_of_rel_same_host hci hClk' hQ' hR hRows hRows' hsame hclk_le
      (by change s1.clock.val ≤ (effNow s now).val; rw [hs1_clk]) hKept'.allowed.2.2.2.2.1
  exact ⟨⟨hKept', hClk', hQ', ⟨cs, hR', hRows', hnb', hdue'⟩,
    hsame.symm ▸ hRel.no_wire_close, hsame.symm ▸ hRel.no_rtt_cleared,
    hsame.symm ▸ hRel.open_first⟩, hAt, hOnTime⟩

/-- `Layer.emit` on `Prepared.Reset` (unconditional, both 20-byte and 32-byte TS resets). -/
theorem emit_reset_rel {s : Tcp M Bf Rn Rw Ow Ls} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (rq : fictionet_interface_datagrams.IpSend U32 Unit) (out : Slice U8)
    (hRel : TcpTopRel mem laws config key s l h)
    (hp : s.prepared = Prepared.Reset)
    (hpos : 0 < s.owed_len.val)
    (hrq : send_of_owed (((owedLaw laws).view s.owed).val[s.owed_start.val]'hRel.clock_inv.owed_start_lt)
      (if (((owedLaw laws).view s.owed).val[s.owed_start.val]'hRel.clock_inv.owed_start_lt).ts_present
       then 32#usize else fictionet_proto_tcp.segment.FIXED_LEN) = ok rq)
    (hout : out.length =
      if (((owedLaw laws).view s.owed).val[s.owed_start.val]'hRel.clock_inv.owed_start_lt).ts_present
      then 32 else 20) :
    ∃ s'' out' es, (tcpTakes mem).LayerInst.emit s now out = ok (s'', out') ∧
      out'.length = (if (((owedLaw laws).view s.owed).val[s.owed_start.val]'hRel.clock_inv.owed_start_lt).ts_present
        then 32 else 20) ∧
      TcpTopRel mem laws config key s'' (l ++ es) (h ++ [.down (.unit rq out'.val)]) ∧
      (tcpHostForm config.receive_bytes key).At ((tcpHostForm config.receive_bytes key).clock l now) es ∧
      OnTime (tcpHostForm config.receive_bytes key) l es
        ((tcpHostForm config.receive_bytes key).clock l now)
        ((tcpHostForm config.receive_bytes key).clock l now) := by
  have hci := hRel.clock_inv
  have hq := hRel.host_queue
  let s1 := stepped s now
  have hs1_ow : s1.owed = s.owed := by unfold s1 stepped; split <;> rfl
  have hs1_os : s1.owed_start = s.owed_start := by unfold s1 stepped; split <;> rfl
  have hs1_ol : s1.owed_len = s.owed_len := by unfold s1 stepped; split <;> rfl
  have hs1_dm : s1.deferred_mask = s.deferred_mask := by unfold s1 stepped; split <;> rfl
  have hs1_da : s1.deferred_at = s.deferred_at := by unfold s1 stepped; split <;> rfl
  have hs1_prep : s1.prepared = Prepared.Reset := by unfold s1 stepped; split <;> exact hp
  have hs1_pop : popDeferredAt s1 = popDeferredAt s := by unfold popDeferredAt; rw [hs1_dm, hs1_da]
  have hstart1 : s1.owed_start.val < ((owedLaw laws).view s1.owed).length := by
    rw [hs1_ow, hs1_os]; exact hci.owed_start_lt
  have hlen1 : s1.owed_len.val ≤ ((owedLaw laws).view s1.owed).length := by
    rw [hs1_ow, hs1_ol]; exact hci.owed_len_le
  have hpos1 : 0 < s1.owed_len.val := by rw [hs1_ol]; exact hpos
  have ho_eq : ((owedLaw laws).view s1.owed).val[s1.owed_start.val]'hstart1 =
      ((owedLaw laws).view s.owed).val[s.owed_start.val]'hci.owed_start_lt := by
    simp only [hs1_ow, hs1_os]
  obtain ⟨a, d, out', r, hwr, hav, hdv, halt, hlen', henc_eq, hsp, hdp, hsq, hak, hfl, hwn, hur, hop, hdt⟩ :=
    write_reset_exact (mem := mem) (laws := laws) s1 out hstart1 hlen1 hpos1 (by rw [ho_eq]; exact hout)
  rw [hs1_os, hs1_ow] at hav
  rw [hs1_ol] at hdv
  rw [hs1_ow] at halt
  rw [ho_eq] at hlen' henc_eq hsp hdp hsq hak hfl hop
  set o := ((owedLaw laws).view s.owed).val[s.owed_start.val]'hci.owed_start_lt
  let s'' : Tcp M Bf Rn Rw Ow Ls :=
    { s1 with
      owed_start := a, owed_len := d,
      deferred_mask := s.deferred_mask &&& ~~~DEFERRED_OWED,
      deferred_at := popDeferredAt s,
      prepared := Prepared.Nothing }
  have hemit : (tcpTakes mem).LayerInst.emit s now out = ok (s'', out') := by
    change Tcp.write_chosen mem s now out = ok (s'', out')
    unfold Tcp.write_chosen
    rw [step_clock_eq, bind_ok]
    have hsp' : (stepped s now).prepared = Prepared.Reset := hs1_prep
    simp only [uncurry_apply_pair, hsp']
    rw [hwr, bind_ok]
    simp only [uncurry_apply_pair, hs1_dm, hs1_pop, s'']
  obtain ⟨ost, host_eq, host_len, host_rep, -⟩ := hq.owed_match
  have hrep_ne : ost.replies ≠ [] := by intro h0; rw [h0] at host_len; simp at host_len; omega
  rcases List.exists_cons_of_ne_nil hrep_ne with ⟨entry, rest, hrep_eq⟩
  obtain ⟨item0, ent0, hitem0, hent0, hmatch⟩ := host_rep 0 hpos
  have hidx0 : (s.owed_start.val + 0) % ((owedLaw laws).view s.owed).length = s.owed_start.val := by
    rw [Nat.add_zero, Nat.mod_eq_of_lt hci.owed_start_lt]
  rw [hidx0, List.getElem?_eq_getElem hci.owed_start_lt] at hitem0
  obtain rfl := Option.some.inj hitem0
  rw [hrep_eq] at hent0
  obtain rfl := Option.some.inj hent0
  have hlen_u_le : (if o.ts_present then 32#usize else fictionet_proto_tcp.segment.FIXED_LEN).val ≤ 4294967295 := by
    cases o.ts_present <;> simp [fictionet_proto_tcp.segment.FIXED_LEN]
  obtain ⟨hrq_src, hrq_dst, hrq_proto, hrq_tos, hrq_hop, hrq_df, hrq_pay⟩ :=
    send_of_owed_fields o _ hlen_u_le rq hrq
  have hrq_pay' : rq.payload.val = if o.ts_present then 32 else 20 := by
    rw [hrq_pay]; cases o.ts_present <;> simp [fictionet_proto_tcp.segment.FIXED_LEN]
  have hclk_le : s.clock.val ≤ (effNow s now).val := by rw [effNow_val]; exact Nat.le_max_right _ _
  have hprs_ex : ∃ prs, pendingReports l = some prs := by
    obtain ⟨prs, hprs, -⟩ := hq.pending_reports_match; exact ⟨prs, hprs⟩
  obtain ⟨prs, hprs⟩ := hprs_ex
  cases entry with
  | reply arr seg bs =>
    obtain ⟨ha_dst, ha_src, ho_tos, ho_hop, hseg_sp, hseg_dp, hseg_sq, hseg_ak, hseg_fl,
      hseg_wn, hseg_ur, hseg_dt, hseg_op, hbs_eq, _⟩ := hmatch
    let ev : CallsEv Msg := .sendReply (effNow s now).val arr seg bs
    have hocts_eq : tcpOcts out'.val = bs := by
      rw [henc_eq, hbs_eq]
      exact encode_eq_of_fields _ r seg (hsp.trans hseg_sp.symm) (hdp.trans hseg_dp.symm)
        (hsq.trans hseg_sq.symm) (hak.trans hseg_ak.symm) (hfl.trans hseg_fl.symm)
        (hwn.trans hseg_wn.symm) (hur.trans hseg_ur.symm) (hop.trans hseg_op.symm) (hdt.trans hseg_dt.symm)
    have hstep : HostCalls.owedStep ost ev = some { ost with replies := rest } := by
      simp [HostCalls.owedStep, ev, hrep_eq]
    have hnd : NonDecreasing (l ++ [ev]) :=
      nonDecreasing_append_singleton hci.non_decreasing
        (fun e he ta hta => le_trans (calls_time_le_clock hci e he ta hta) hclk_le) rfl
    have hKept' : Kept (tcpHostForm config.receive_bytes key) tcpReading (l ++ [ev])
        (h ++ [.down (.unit rq out'.val)]) :=
      kept_append_down_unit hRel.kept (by simp [toHostLog, ev]) rfl rfl rfl rfl
        (by
          simp only [tcpReading]
          exact ⟨hrq_src.trans ha_dst.symm, hrq_dst.trans ha_src.symm, hrq_proto,
            by rw [hrq_pay', ← hlen'], hocts_eq⟩)
        ⟨{ ost with replies := rest }, by unfold owedState at host_eq ⊢; rw [owedFrom_append, host_eq]; simp [owedFrom, hstep]⟩
        ⟨prs, by unfold pendingReports at hprs ⊢; rw [pendingReportsFrom_append, hprs]; rfl⟩
        hnd
    obtain ⟨hRel'', hAt, hOn⟩ := pop_owed_rel_core (mem := mem) (laws := laws) (config := config) (key := key)
      now a d ev ost (.reply arr seg bs) rest hRel hpos hav hdv halt host_eq hrep_eq hstep
      rfl (by simp [toHostLog, ev]) (fun _ => rfl) hKept'
      (recoverable_back_of_own ⟨rfl, rfl⟩ rfl (by rw [← hci.clock_eq]; exact hclk_le))
    exact ⟨s'', out', [ev], hemit, hlen', hRel'', hAt, hOn⟩
  | conn src' dst' tx more =>
    obtain ⟨hsrc', hdst', hds, htl, hseg_sp, hseg_dp, hseg_sq, hseg_ak, hseg_fl,
      hseg_wn, hseg_ur, hseg_dt, hseg_op, hbs_eq, hdf, hect, _⟩ := hmatch
    let ev : CallsEv Msg := .sendConnReply (effNow s now).val src' dst' tx more
    have hocts_eq : tcpOcts out'.val = tx.bytes := by
      rw [henc_eq, hbs_eq]
      exact encode_eq_of_fields _ r tx.seg (hsp.trans hseg_sp.symm) (hdp.trans hseg_dp.symm)
        (hsq.trans hseg_sq.symm) (hak.trans hseg_ak.symm) (hfl.trans hseg_fl.symm)
        (hwn.trans hseg_wn.symm) (hur.trans hseg_ur.symm) (hop.trans hseg_op.symm) (hdt.trans hseg_dt.symm)
    have hstep : HostCalls.owedStep ost ev = some { ost with replies := rest } := by
      simp [HostCalls.owedStep, ev, hrep_eq]
    have hnd : NonDecreasing (l ++ [ev]) :=
      nonDecreasing_append_singleton hci.non_decreasing
        (fun e he ta hta => le_trans (calls_time_le_clock hci e he ta hta) hclk_le) rfl
    have hKept' : Kept (tcpHostForm config.receive_bytes key) tcpReading (l ++ [ev])
        (h ++ [.down (.unit rq out'.val)]) :=
      kept_append_down_unit hRel.kept (by simp [toHostLog, ev]) rfl rfl rfl rfl
        (by
          simp only [tcpReading]
          exact ⟨hrq_src.trans hsrc'.symm, hrq_dst.trans hdst'.symm, hrq_proto,
            hrq_df.trans hdf.symm, by rw [hrq_tos]; exact hds,
            fun v hv => htl v (by rw [← hrq_hop]; exact hv),
            by rw [hrq_tos]; exact hect.symm, by rw [hrq_pay', ← hlen'], hocts_eq⟩)
        ⟨{ ost with replies := rest }, by unfold owedState at host_eq ⊢; rw [owedFrom_append, host_eq]; simp [owedFrom, hstep]⟩
        ⟨prs, by unfold pendingReports at hprs ⊢; rw [pendingReportsFrom_append, hprs]; rfl⟩
        hnd
    obtain ⟨hRel'', hAt, hOn⟩ := pop_owed_rel_core (mem := mem) (laws := laws) (config := config) (key := key)
      now a d ev ost (.conn src' dst' tx more) rest hRel hpos hav hdv halt host_eq hrep_eq hstep
      rfl (by simp [toHostLog, ev]) (fun _ => rfl) hKept'
      (recoverable_back_of_own ⟨rfl, rfl⟩ rfl (by rw [← hci.clock_eq]; exact hclk_le))
    exact ⟨s'', out', [ev], hemit, hlen', hRel'', hAt, hOn⟩

/-- `Layer.unsent` on `Prepared.Reset` (unconditional, both 20-byte and 32-byte TS resets). -/
theorem unsent_reset_rel {s : Tcp M Bf Rn Rw Ow Ls} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (rq : fictionet_interface_datagrams.IpSend U32 Unit) (f : Nr)
    (hRel : TcpTopRel mem laws config key s l h)
    (hp : s.prepared = Prepared.Reset)
    (hpos : 0 < s.owed_len.val)
    (hrq : send_of_owed (((owedLaw laws).view s.owed).val[s.owed_start.val]'hRel.clock_inv.owed_start_lt)
      (if (((owedLaw laws).view s.owed).val[s.owed_start.val]'hRel.clock_inv.owed_start_lt).ts_present
       then 32#usize else fictionet_proto_tcp.segment.FIXED_LEN) = ok rq) :
    ∃ s'' es, (tcpTakes mem).LayerInst.unsent s now f = ok s'' ∧
      TcpTopRel mem laws config key s'' (l ++ es) (h ++ [.down (.request rq), .unsent f]) ∧
      (tcpHostForm config.receive_bytes key).At ((tcpHostForm config.receive_bytes key).clock l now) es ∧
      OnTime (tcpHostForm config.receive_bytes key) l es
        ((tcpHostForm config.receive_bytes key).clock l now)
        ((tcpHostForm config.receive_bytes key).clock l now) := by
  have hci := hRel.clock_inv
  have hq := hRel.host_queue
  let s1 := stepped s now
  have hs1_ow : s1.owed = s.owed := by unfold s1 stepped; split <;> rfl
  have hs1_os : s1.owed_start = s.owed_start := by unfold s1 stepped; split <;> rfl
  have hs1_ol : s1.owed_len = s.owed_len := by unfold s1 stepped; split <;> rfl
  have hs1_dm : s1.deferred_mask = s.deferred_mask := by unfold s1 stepped; split <;> rfl
  have hs1_da : s1.deferred_at = s.deferred_at := by unfold s1 stepped; split <;> rfl
  have hs1_prep : s1.prepared = Prepared.Reset := by unfold s1 stepped; split <;> exact hp
  have hs1_pop : popDeferredAt s1 = popDeferredAt s := by unfold popDeferredAt; rw [hs1_dm, hs1_da]
  have hstart1 : s1.owed_start.val < ((owedLaw laws).view s1.owed).length := by
    rw [hs1_ow, hs1_os]; exact hci.owed_start_lt
  have hlen1 : s1.owed_len.val ≤ ((owedLaw laws).view s1.owed).length := by
    rw [hs1_ow, hs1_ol]; exact hci.owed_len_le
  have hpos1 : 0 < s1.owed_len.val := by rw [hs1_ol]; exact hpos
  obtain ⟨_, a, d, htake, _, hav, hdv, halt⟩ := take_owed_exact (mem := mem) (laws := laws) s1 hstart1 hlen1 hpos1
  rw [hs1_os, hs1_ow] at hav
  rw [hs1_ol] at hdv
  rw [hs1_ow] at halt
  set o := ((owedLaw laws).view s.owed).val[s.owed_start.val]'hci.owed_start_lt
  let s'' : Tcp M Bf Rn Rw Ow Ls :=
    { s1 with
      owed_start := a, owed_len := d,
      deferred_mask := s.deferred_mask &&& ~~~DEFERRED_OWED,
      deferred_at := popDeferredAt s,
      prepared := Prepared.Nothing }
  have hunsent : (tcpTakes mem).LayerInst.unsent s now f = ok s'' := by
    change Tcp.refused_chosen mem s now = ok s''
    unfold Tcp.refused_chosen
    rw [hp]
    unfold Tcp.unsent_chosen
    rw [step_clock_eq, bind_ok]
    have hsp' : (stepped s now).prepared = Prepared.Reset := hs1_prep
    simp only [uncurry_apply_pair, hsp']
    rw [htake, bind_ok]
    simp only [uncurry_apply_pair, hs1_dm, hs1_pop, s'']
  obtain ⟨ost, host_eq, host_len, host_rep, -⟩ := hq.owed_match
  have hrep_ne : ost.replies ≠ [] := by intro h0; rw [h0] at host_len; simp at host_len; omega
  rcases List.exists_cons_of_ne_nil hrep_ne with ⟨entry, rest, hrep_eq⟩
  obtain ⟨item0, ent0, hitem0, hent0, hmatch⟩ := host_rep 0 hpos
  have hidx0 : (s.owed_start.val + 0) % ((owedLaw laws).view s.owed).length = s.owed_start.val := by
    rw [Nat.add_zero, Nat.mod_eq_of_lt hci.owed_start_lt]
  rw [hidx0, List.getElem?_eq_getElem hci.owed_start_lt] at hitem0
  obtain rfl := Option.some.inj hitem0
  rw [hrep_eq] at hent0
  obtain rfl := Option.some.inj hent0
  have hlen_u_le : (if o.ts_present then 32#usize else fictionet_proto_tcp.segment.FIXED_LEN).val ≤ 4294967295 := by
    cases o.ts_present <;> simp [fictionet_proto_tcp.segment.FIXED_LEN]
  obtain ⟨hrq_src, hrq_dst, hrq_proto, hrq_tos, hrq_hop, hrq_df, hrq_pay⟩ :=
    send_of_owed_fields o _ hlen_u_le rq hrq
  have hrq_pay' : rq.payload.val = if o.ts_present then 32 else 20 := by
    rw [hrq_pay]; cases o.ts_present <;> simp [fictionet_proto_tcp.segment.FIXED_LEN]
  have hclk_le : s.clock.val ≤ (effNow s now).val := by rw [effNow_val]; exact Nat.le_max_right _ _
  obtain ⟨prs, hprs, -⟩ := hq.pending_reports_match
  cases entry with
  | reply arr seg bs =>
    obtain ⟨ha_dst, ha_src, _, _, _, _, _, _, _, _, _, hseg_dt, hseg_op, hbs_eq, _⟩ := hmatch
    have hbs_len : bs.length = if o.ts_present then 32 else 20 := by
      rw [hbs_eq]
      change seg.options = if o.ts_present then
        [TcpProtoSpec.TcpOption.timestamps (UInt32.ofNat o.ts_val.val) (UInt32.ofNat o.ts_ecr.val)]
        else [] at hseg_op
      cases hts : o.ts_present <;>
        simp [TcpProtoSpec.WireRoundTrip.encode, TcpProtoSpec.WireRoundTrip.frame,
          TcpProtoSpec.WireRoundTrip.headerBytes, TcpProtoSpec.WireRoundTrip.optionAreaOf,
          TcpProtoSpec.WireRoundTrip.optionBytes, TcpProtoSpec.WireRoundTrip.encodeOption,
          TcpProtoSpec.WireRoundTrip.be4, hseg_op, hseg_dt, hts]
    let ev : CallsEv Msg := .unsentReply (effNow s now).val arr seg bs (tcpIpRefusalOf f)
    have hstep : HostCalls.owedStep ost ev = some { ost with replies := rest } := by
      simp [HostCalls.owedStep, ev, hrep_eq]
    have hnd : NonDecreasing (l ++ [ev]) :=
      nonDecreasing_append_singleton hci.non_decreasing
        (fun e he ta hta => le_trans (calls_time_le_clock hci e he ta hta) hclk_le) rfl
    have hKept' : Kept (tcpHostForm config.receive_bytes key) tcpReading (l ++ [ev])
        (h ++ [.down (.request rq), .unsent f]) :=
      kept_append_down_unsent hRel.kept (by simp [toHostLog, ev]) rfl rfl rfl rfl
        (by
          simp only [tcpReading]
          exact ⟨hrq_src.trans ha_dst.symm, hrq_dst.trans ha_src.symm, hrq_proto,
            hrq_pay'.trans hbs_len.symm⟩)
        ⟨{ ost with replies := rest }, by unfold owedState at host_eq ⊢; rw [owedFrom_append, host_eq]; simp [owedFrom, hstep]⟩
        ⟨prs, by unfold pendingReports at hprs ⊢; rw [pendingReportsFrom_append, hprs]; rfl⟩
        hnd
    obtain ⟨hRel'', hAt, hOn⟩ := pop_owed_rel_core (mem := mem) (laws := laws) (config := config) (key := key)
      now a d ev ost (.reply arr seg bs) rest hRel hpos hav hdv halt host_eq hrep_eq hstep
      rfl (by simp [toHostLog, ev]) (fun _ => rfl) hKept'
      (recoverable_back_of_equiv_own (ev' := .sendReply (effNow s now).val arr seg bs)
        ⟨rfl, rfl⟩ rfl rfl (by rw [← hci.clock_eq]; exact hclk_le) rfl
        (fun st => by cases hrep : st.replies with | nil => rfl | cons x xs => cases x <;> rfl)
        (fun _ => rfl) (fun _ _ => ⟨(by intro h; dsimp [ev] at h; cases h), (by intro h; cases h)⟩))
    exact ⟨s'', [ev], hunsent, hRel'', hAt, hOn⟩
  | conn src' dst' tx more =>
    obtain ⟨hsrc', hdst', hds, htl, _, _, _, _, _, _, _, hseg_dt, hseg_op, hbs_eq, hdf, hect, _⟩ := hmatch
    have hbs_len : tx.bytes.length = if o.ts_present then 32 else 20 := by
      rw [hbs_eq]
      change tx.seg.options = if o.ts_present then
        [TcpProtoSpec.TcpOption.timestamps (UInt32.ofNat o.ts_val.val) (UInt32.ofNat o.ts_ecr.val)]
        else [] at hseg_op
      cases hts : o.ts_present <;>
        simp [TcpProtoSpec.WireRoundTrip.encode, TcpProtoSpec.WireRoundTrip.frame,
          TcpProtoSpec.WireRoundTrip.headerBytes, TcpProtoSpec.WireRoundTrip.optionAreaOf,
          TcpProtoSpec.WireRoundTrip.optionBytes, TcpProtoSpec.WireRoundTrip.encodeOption,
          TcpProtoSpec.WireRoundTrip.be4, hseg_op, hseg_dt, hts]
    let ev : CallsEv Msg := .unsentConnReply (effNow s now).val src' dst' tx more (tcpIpRefusalOf f)
    have hstep : HostCalls.owedStep ost ev = some { ost with replies := rest } := by
      simp [HostCalls.owedStep, ev, hrep_eq]
    have hnd : NonDecreasing (l ++ [ev]) :=
      nonDecreasing_append_singleton hci.non_decreasing
        (fun e he ta hta => le_trans (calls_time_le_clock hci e he ta hta) hclk_le) rfl
    have hKept' : Kept (tcpHostForm config.receive_bytes key) tcpReading (l ++ [ev])
        (h ++ [.down (.request rq), .unsent f]) :=
      kept_append_down_unsent hRel.kept (by simp [toHostLog, ev]) rfl rfl rfl rfl
        (by
          simp only [tcpReading]
          exact ⟨hrq_src.trans hsrc'.symm, hrq_dst.trans hdst'.symm, hrq_proto,
            hrq_df.trans hdf.symm, by rw [hrq_tos]; exact hds,
            fun v hv => htl v (by rw [← hrq_hop]; exact hv),
            by rw [hrq_tos]; exact hect.symm, hrq_pay'.trans hbs_len.symm⟩)
        ⟨{ ost with replies := rest }, by unfold owedState at host_eq ⊢; rw [owedFrom_append, host_eq]; simp [owedFrom, hstep]⟩
        ⟨prs, by unfold pendingReports at hprs ⊢; rw [pendingReportsFrom_append, hprs]; rfl⟩
        hnd
    obtain ⟨hRel'', hAt, hOn⟩ := pop_owed_rel_core (mem := mem) (laws := laws) (config := config) (key := key)
      now a d ev ost (.conn src' dst' tx more) rest hRel hpos hav hdv halt host_eq hrep_eq hstep
      rfl (by simp [toHostLog, ev]) (fun _ => rfl) hKept'
      (recoverable_back_of_equiv_own (ev' := .sendConnReply (effNow s now).val src' dst' tx more)
        ⟨rfl, rfl⟩ rfl rfl (by rw [← hci.clock_eq]; exact hclk_le) rfl
        (fun st => by cases hrep : st.replies with | nil => rfl | cons x xs => cases x <;> rfl)
        (fun _ => rfl) (fun _ _ => ⟨(by intro h; dsimp [ev] at h; cases h), (by intro h; cases h)⟩))
    exact ⟨s'', [ev], hunsent, hRel'', hAt, hOn⟩

#print axioms step_clock_rel_with_reads
#print axioms step_clock_rel
#print axioms deferred_reset_rel
#print axioms deferred_row_rel
#print axioms offer_reset_rel
#print axioms emit_reset_rel
#print axioms unsent_reset_rel

end EmitUnsentReset

end TcpLayerTopTimersReset
