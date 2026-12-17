import RfcFormTcpCalls.PathAndReceive
import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.Cubic
import AddressOctets
import Pool
import TcpProtoSpec.SackRecovery
import CodecMeaning.Copy
import TcpProtoSpec.SendStream
import Sockets.Spec.Core
import TcpLayer.Effect.Tcp.StepClock
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Recoverable.ConnLogs
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Effect.Conn.Constants
import TcpLayer.Effect.Tcp.Constants
import TcpLayer.Effect.Tcp.After
import TcpLayer.Effect.Tcp.OweWithTs
import TcpLayer.Effect.Tcp.TakeOwed
import TcpLayer.Lemmas.Cookie.Tag
import TcpLayer.Effect.Cookie.SentAt

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerStepClock (stepped effNow step_clock_eq effNow_val stepped_clock clockAt clockAt_val)
open TcpLayerScoreboard (ok_inj bind_ok_inv add_ok sub_ok ok_of_spec)

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}
set_option linter.unusedSimpArgs false
set_option quotPrecheck false

namespace TcpLayerTopTimersReset

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

section Helpers

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

/-! # Phase 4: `step_clock`, `deferred`, `offer_reset`, and `Prepared.Reset` `emit`/`unsent`

All same-host-log Phase 4 transitions (`toHostLog (l ++ es) = toHostLog l`):
* General `NonDecreasing`, `latest`, `At`, and `Kept` append lemmas.
* `step_clock_rel`: `Tcp.step_clock` preserves `TcpTopRel` + `r.At` + `OnTime`.
* `deferred_reset_rel`: `Layer.deferred` on `Prepared.Reset`.
* `deferred_row_rel`: `Layer.deferred` on `Prepared.Row at_`.
* `offer_reset_rel`: `Tcp.offer_reset` flushing a closed row's `Reset.Owed` into `self.owed`.
* `emit_reset_rel` & `unsent_reset_rel`: `Layer.emit` & `Layer.unsent` on `Prepared.Reset`.
-/

/-! ## General `NonDecreasing`, `latest`, `At`, and `Kept` helpers -/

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

variable {M Bf Rn Rw Ow : Type}

theorem calls_time_le_clock {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {receiveBytes : Usize} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)}
    (hClk : ClockInv mem laws receiveBytes key cookieKey deviceMtu s l) :
    ∀ e ∈ l, ∀ ta, e.time = some ta → ta ≤ s.clock.val := by
  intro e he ta hta
  rw [hClk.clock_eq]
  exact latest_ge_of_mem (tcpHostForm receiveBytes deviceMtu key (tcpCookieTags cookieKey)) he hta

theorem effNow_eq_clock {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {receiveBytes : Usize} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} (now : U64)
    (hClk : ClockInv mem laws receiveBytes key cookieKey deviceMtu s l) :
    (effNow s now).val = (tcpHostForm receiveBytes deviceMtu key (tcpCookieTags cookieKey)).clock l now := by
  rw [effNow_val, hClk.clock_eq]
  rfl

theorem kept_append_same_host_silent {receiveBytes : Usize} {key : Std.Array U8 32#usize}
    {l : List (CallsEv Msg)} {h : List LayerEv} {ev : CallsEv Msg}
    (hKept : Kept (tcpHostForm receiveBytes deviceMtu key (tcpCookieTags cookieKey)) tcpReading l h)
    (hhost : toHostLog [ev] = [])
    (hbelow : ev.below = [])
    (habove : ev.above = [])
    (hup : ev.up = [])
    (hdown : ev.down = [])
    (howed : ∃ ost', owedState (l ++ [ev]) = some ost')
    (hprs : ∃ prs', pendingReports (l ++ [ev]) = some prs')
    (hnd : NonDecreasing (l ++ [ev])) :
    Kept (tcpHostForm receiveBytes deviceMtu key (tcpCookieTags cookieKey)) tcpReading (l ++ [ev]) h := by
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
    · exact ⟨by simpa only [HostChallengeThrottleOk, hostEq] using hKept.allowed.2.2.2.2.2.1,
        pathAndReceiveOk_append hKept.allowed.2.2.2.2.2.2 (fun x hx => by
          simp only [List.mem_singleton] at hx; subst hx; exact CallsEv.sizeQuiet_of_hostless hhost)
          (fun x hx => by
            simp only [List.mem_singleton] at hx; subst hx
            exact CallsEv.receiveQuiet_of_above_nil habove)⟩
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
    (hKept : Kept (tcpHostForm receiveBytes deviceMtu key (tcpCookieTags cookieKey)) tcpReading l h)
    (hhost : toHostLog [ev] = [])
    (hbelow : ev.below = [])
    (habove : ev.above = [])
    (hup : ev.up = [])
    (hdown : ev.down = [d])
    (hrd : tcpReading.down (.unit rq octets) d)
    (howed : ∃ ost', owedState (l ++ [ev]) = some ost')
    (hprs : ∃ prs', pendingReports (l ++ [ev]) = some prs')
    (hnd : NonDecreasing (l ++ [ev])) :
    Kept (tcpHostForm receiveBytes deviceMtu key (tcpCookieTags cookieKey)) tcpReading (l ++ [ev]) (h ++ [.down (.unit rq octets)]) := by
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
    · exact ⟨by simpa only [HostChallengeThrottleOk, hostEq] using hKept.allowed.2.2.2.2.2.1,
        pathAndReceiveOk_append hKept.allowed.2.2.2.2.2.2 (fun x hx => by
          simp only [List.mem_singleton] at hx; subst hx; exact CallsEv.sizeQuiet_of_hostless hhost)
          (fun x hx => by
            simp only [List.mem_singleton] at hx; subst hx
            exact CallsEv.receiveQuiet_of_above_nil habove)⟩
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
    (hKept : Kept (tcpHostForm receiveBytes deviceMtu key (tcpCookieTags cookieKey)) tcpReading l h)
    (hhost : toHostLog [ev] = [])
    (hbelow : ev.below = [(tcpRefusalOf f).below])
    (habove : ev.above = [])
    (hup : ev.up = [])
    (hdown : ev.down = [d])
    (hrd : tcpReading.down (.request rq) d)
    (howed : ∃ ost', owedState (l ++ [ev]) = some ost')
    (hprs : ∃ prs', pendingReports (l ++ [ev]) = some prs')
    (hnd : NonDecreasing (l ++ [ev])) :
    Kept (tcpHostForm receiveBytes deviceMtu key (tcpCookieTags cookieKey)) tcpReading (l ++ [ev])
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
      cases f <;> simp [tcpRefusalOf, IpRefusal.below, CallsEv.below] at hbelow
    · exact ⟨by simpa only [HostChallengeThrottleOk, hostEq] using hKept.allowed.2.2.2.2.2.1,
        pathAndReceiveOk_append hKept.allowed.2.2.2.2.2.2 (fun x hx => by
          simp only [List.mem_singleton] at hx; subst hx; exact CallsEv.sizeQuiet_of_hostless hhost)
          (fun x hx => by
            simp only [List.mem_singleton] at hx; subst hx
            exact CallsEv.receiveQuiet_of_above_nil habove)⟩
  · rw [List.flatMap_append, tookBelow_append]
    change l.flatMap CallsEv.below ++ (ev.below ++ []) =
      tookBelow tcpReading [] h ++ ([] ++ ([(tcpRefusalOf f).below] ++ []))
    rw [hbelow, List.append_nil, List.nil_append]
    exact congrArg (· ++ [(tcpRefusalOf f).below]) hKept.below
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

theorem recoverable_back_of_own {receiveBytes : Usize} {key : Std.Array U8 32#usize}
    {l : List (CallsEv Msg)} {ev : CallsEv Msg} {t : Nat}
    (hown : (tcpHostForm receiveBytes deviceMtu key (tcpCookieTags cookieKey)).Own ev)
    (hev_t : ev.time = some t)
    (hle : (tcpHostForm receiveBytes deviceMtu key (tcpCookieTags cookieKey)).latest l ≤ t)
    (hrec : (tcpHostForm receiveBytes deviceMtu key (tcpCookieTags cookieKey)).Recoverable (l ++ [ev])
      ((tcpHostForm receiveBytes deviceMtu key (tcpCookieTags cookieKey)).latest (l ++ [ev]))) :
    (tcpHostForm receiveBytes deviceMtu key (tcpCookieTags cookieKey)).Recoverable l ((tcpHostForm receiveBytes deviceMtu key (tcpCookieTags cookieKey)).latest l) := by
  obtain ⟨ext, hex_own, hex_from, hex_fin⟩ := hrec
  have hlat : (tcpHostForm receiveBytes deviceMtu key (tcpCookieTags cookieKey)).latest (l ++ [ev]) = t := by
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

theorem nonDecreasing_swap_same_time {l ext : List (CallsEv Msg)} {e1 e2 : CallsEv Msg}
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

end Helpers

section Deferred

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

/-! ## `Layer.deferred` on `Prepared.Reset` and `Prepared.Row` -/

theorem bv8_or_and_right (a b c : BitVec 8) : ((a ||| b) &&& c) = ((a &&& c) ||| (b &&& c)) := by
  apply BitVec.eq_of_getElem_eq
  intro i hi
  simp only [BitVec.getElem_and, BitVec.getElem_or]
  cases a[i] <;> cases b[i] <;> cases c[i] <;> rfl

theorem deferred_mask_bits_or_owed (m : U8)
    (h : (m &&& ~~~(DEFERRED_ROWS ||| DEFERRED_OWED)) = 0#u8) :
    ((m ||| DEFERRED_OWED) &&& ~~~(DEFERRED_ROWS ||| DEFERRED_OWED)) = 0#u8 := by
  apply UScalar.eq_of_val_eq
  have h1 : (DEFERRED_OWED &&& ~~~(DEFERRED_ROWS ||| DEFERRED_OWED)).bv = 0#8 := by
    rewrite [DEFERRED_ROWS_eq, DEFERRED_OWED_eq]; decide
  have hbv : ((m ||| DEFERRED_OWED) &&& ~~~(DEFERRED_ROWS ||| DEFERRED_OWED)).bv = 0#8 := by
    rw [UScalar.bv_and, UScalar.bv_or, bv8_or_and_right]
    have hm : (m &&& ~~~(DEFERRED_ROWS ||| DEFERRED_OWED)).bv = 0#8 := by rw [h]; rfl
    rw [← UScalar.bv_and, hm, ← UScalar.bv_and, h1]; simp
  exact congrArg BitVec.toNat hbv

theorem deferred_mask_bits_or_rows (m : U8)
    (h : (m &&& ~~~(DEFERRED_ROWS ||| DEFERRED_OWED)) = 0#u8) :
    ((m ||| DEFERRED_ROWS) &&& ~~~(DEFERRED_ROWS ||| DEFERRED_OWED)) = 0#u8 := by
  apply UScalar.eq_of_val_eq
  have h1 : (DEFERRED_ROWS &&& ~~~(DEFERRED_ROWS ||| DEFERRED_OWED)).bv = 0#8 := by
    rewrite [DEFERRED_ROWS_eq, DEFERRED_OWED_eq]; decide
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

theorem or_deferred_owed_ne_zero (m : U8) : (m ||| DEFERRED_OWED) ≠ 0#u8 := by
  intro h0
  have hbv : ((m ||| DEFERRED_OWED) &&& DEFERRED_OWED).bv = DEFERRED_OWED.bv := by
    rw [UScalar.bv_and, UScalar.bv_or, bv8_or_self_and]
  rw [h0] at hbv
  have hne : (0#u8 &&& DEFERRED_OWED).bv ≠ DEFERRED_OWED.bv := by
    rewrite [DEFERRED_OWED_eq]; decide
  exact hne hbv

theorem or_deferred_rows_ne_zero (m : U8) : (m ||| DEFERRED_ROWS) ≠ 0#u8 := by
  intro h0
  have hbv : ((m ||| DEFERRED_ROWS) &&& DEFERRED_ROWS).bv = DEFERRED_ROWS.bv := by
    rw [UScalar.bv_and, UScalar.bv_or, bv8_or_self_and]
  rw [h0] at hbv
  have hne : (0#u8 &&& DEFERRED_ROWS).bv ≠ DEFERRED_ROWS.bv := by
    rewrite [DEFERRED_ROWS_eq]; decide
  exact hne hbv

theorem or_deferred_rows_and_rows_ne_zero (m : U8) :
    ((m ||| DEFERRED_ROWS) &&& DEFERRED_ROWS) ≠ 0#u8 := by
  intro h0
  have hbv : ((m ||| DEFERRED_ROWS) &&& DEFERRED_ROWS).bv = DEFERRED_ROWS.bv := by
    rw [UScalar.bv_and, UScalar.bv_or, bv8_or_self_and]
  rw [h0] at hbv
  have hne : (0#u8 : U8).bv ≠ DEFERRED_ROWS.bv := by rewrite [DEFERRED_ROWS_eq]; decide
  exact hne hbv

theorem or_deferred_owed_and_rows_ne_of (m : U8)
    (h : (m &&& DEFERRED_ROWS) ≠ 0#u8) :
    ((m ||| DEFERRED_OWED) &&& DEFERRED_ROWS) ≠ 0#u8 := by
  intro h0
  apply h
  apply UScalar.eq_of_val_eq
  have hdisj : (DEFERRED_OWED &&& DEFERRED_ROWS).bv = 0#8 := by
    rewrite [DEFERRED_OWED_eq, DEFERRED_ROWS_eq]; decide
  have hbv : (m &&& DEFERRED_ROWS).bv = ((m ||| DEFERRED_OWED) &&& DEFERRED_ROWS).bv := by
    symm
    rw [UScalar.bv_and, UScalar.bv_or, bv8_or_and_right, ← UScalar.bv_and,
      ← UScalar.bv_and, hdisj]
    simp
  rw [h0] at hbv
  exact congrArg BitVec.toNat hbv

theorem or_deferred_rows_and_owed_eq (m : U8) :
    ((m ||| DEFERRED_ROWS) &&& DEFERRED_OWED) = (m &&& DEFERRED_OWED) := by
  apply UScalar.eq_of_val_eq
  have hdisj : (DEFERRED_ROWS &&& DEFERRED_OWED).bv = 0#8 := by
    rewrite [DEFERRED_ROWS_eq, DEFERRED_OWED_eq]; decide
  have hbv : ((m ||| DEFERRED_ROWS) &&& DEFERRED_OWED).bv = (m &&& DEFERRED_OWED).bv := by
    rw [UScalar.bv_and, UScalar.bv_or, bv8_or_and_right, ← UScalar.bv_and,
      ← UScalar.bv_and, hdisj]
    simp
  exact congrArg BitVec.toNat hbv

theorem deferRow_cold_bit (c : U8) :
    ((c ||| conn.COLD_DEFERRED).val &&& conn.COLD_DEFERRED.val) ≠ 0 := by
  rw [← UScalar.val_and]
  have hbv : ((c ||| conn.COLD_DEFERRED) &&& conn.COLD_DEFERRED).bv = conn.COLD_DEFERRED.bv := by
    rw [UScalar.bv_and, UScalar.bv_or, bv8_or_self_and]
  have hv : ((c ||| conn.COLD_DEFERRED) &&& conn.COLD_DEFERRED).val = conn.COLD_DEFERRED.val :=
    congrArg BitVec.toNat hbv
  rw [hv]
  rewrite [conn.COLD_DEFERRED_eq]; decide

end Deferred

section OfferReset

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

/-! ## `Tcp.offer_reset` flushing a closed row's `Reset.Owed` into `self.owed` -/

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

theorem eraseFirstAbort_nodup (nm : Nat) :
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

theorem mem_eraseFirstAbort_iff (nm : Nat) :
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

theorem find_aborts_of_mem_nodup (nm : Nat) (e : QueuedReply) :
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

theorem owe_with_reset_exact
    (s : Tcp M Bf Rn Rw Ow) (ends : conn.Ends) (sq : U32) (tos : U8) (hop : Option U8)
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
      s2.cookies = s.cookies ∧ s2.cookieSentAt = s.cookieSentAt ∧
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
  let s2 : Tcp M Bf Rn Rw Ow := { s with owed := back places1, owed_len := i }
  have howe : Tcp.owe_with_ts mem s ends (.Reset sq) tos hop ts_present ts_val ts_ecr = ok s2 :=
    (TcpEffect.owe_with_ts_effect mem s ends _ tos hop ts_present ts_val ts_ecr _).mpr
      (.reset (r := (true, s2)) rfl
        (.queued hmut (show s.owed_len < Slice.len ((owedLaw laws).view s.owed) from
          (show s.owed_len.val < (Slice.len ((owedLaw laws).view s.owed)).val by
            have := hnge; simp only [ge_iff_le, not_le] at this; exact this)) hat (by unfold TcpEffect.wrapAt; exact hat1) hupd hi))
  refine ⟨s2, howe, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hiv', ?_, ?_⟩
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

end OfferReset

section EmitUnsentReset

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

/-! ## `Layer.emit` and `Layer.unsent` on `Prepared.Reset` -/

theorem encode_eq_of_fields (net : TcpProtoSpec.Network)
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

theorem tcpToAddr_v4_be (x : U32) :
    tcpToAddr (fictionet_core.addresses.Address.V4 (core.num.U32.to_be_bytes x)) =
      AddressesRoutes.Address.v4 x.bv := by
  simp [tcpToAddr, AddressOctets.u32_from_to]

theorem tcpToAddr_v6_be (x : U128) :
    tcpToAddr (fictionet_core.addresses.Address.V6 (core.num.U128.to_be_bytes x)) =
      AddressesRoutes.Address.v6 x.bv := by
  simp [tcpToAddr, AddressOctets.u128_from_to]

def popDeferredAt (s : Tcp M Bf Rn Rw Ow) : U64 :=
  if (s.deferred_mask &&& ~~~DEFERRED_OWED) = 0#u8 then seq.FAR else s.deferred_at

theorem take_owed_exact (s : Tcp M Bf Rn Rw Ow)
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
    simp only [TcpEffect.after_eq]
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
  simp only [TcpEffect.Tcp.take_owed_eq, popDeferredAt]
  rw [(owedLaw laws).as_ref, bind_ok, ho, bind_ok]
  rw [ha, bind_ok, hd, bind_ok]
  simp only [lift, bind_ok]
  split <;> rfl

theorem mask_clear_owed_bits (m : U8)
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

theorem mask_clear_owed_and_owed_zero (m : U8) :
    ((m &&& ~~~DEFERRED_OWED) &&& DEFERRED_OWED) = 0#u8 := by
  apply UScalar.eq_of_val_eq
  have hbv : ((m &&& ~~~DEFERRED_OWED) &&& DEFERRED_OWED).bv = 0#8 := by
    rw [UScalar.bv_and, UScalar.bv_and, UScalar.bv_not, BitVec.and_assoc, BitVec.not_and_self]
    simp
  exact congrArg BitVec.toNat hbv

theorem mask_clear_owed_preserves_rows (m : U8) :
    ((m &&& ~~~DEFERRED_OWED) &&& DEFERRED_ROWS) = (m &&& DEFERRED_ROWS) := by
  apply UScalar.eq_of_val_eq
  have h1 : (~~~DEFERRED_OWED.bv) &&& DEFERRED_ROWS.bv = DEFERRED_ROWS.bv := by
    rewrite [DEFERRED_OWED_eq, DEFERRED_ROWS_eq]; decide
  have hbv : ((m &&& ~~~DEFERRED_OWED) &&& DEFERRED_ROWS).bv = (m &&& DEFERRED_ROWS).bv := by
    rw [UScalar.bv_and, UScalar.bv_and, UScalar.bv_and, UScalar.bv_not, BitVec.and_assoc, h1]
  exact congrArg BitVec.toNat hbv

theorem mod_shift_succ (start k cap : Nat) (_hcap : 0 < cap) :
    ((start + 1) % cap + k) % cap = (start + (k + 1)) % cap := by
  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  congr 1; omega

end EmitUnsentReset
end TcpLayerTopTimersReset
