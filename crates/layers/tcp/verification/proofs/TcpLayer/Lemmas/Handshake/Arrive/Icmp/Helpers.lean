import TcpLayer.Lemmas.Recoverable.Entry
import RfcFormTcpUniq
import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SendStream
import AddressOctets
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Handshake.Host.Log.WireCloseOrigin
import TcpLayer.Lemmas.Handshake.Icmp.Trace.ValidTraceUntimedSnocClosedAbort
import TcpLayer.Lemmas.Handshake.Specs.MatchesPeerSpec
import TcpLayer.Lemmas.Recoverable.ConnLogs
import TcpLayer.Lemmas.Cookie.Tag

/-! # TcpLayerTopHandshakeArriveIcmp: entry times, caSum, IncReopens and HostCalls helpers for two appended entries -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopHandshakeSpecs
open TcpLayerTopHandshakeHostLog
open TcpLayerTopHandshakeUserTrace
open TcpLayerTopHandshakeReclaim
open TcpLayerTopHandshakeIcmpTrace
open TcpLayerTopRecoverable
set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}
set_option linter.unusedSimpArgs false

namespace TcpLayerTopHandshakeArriveIcmp

variable {cookies : Option TcpProtoSpec.Cookie.Tag}

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}
open TcpLayerScoreboard (ok_inj)

/-! ## Pure helpers for entry times, `caSum`, `IncReopens`, and `HostCalls` -/

theorem inc_entries_time_le {Secret M : Type}
    {cfgOf : Secret → NamedConfig} {secret : Secret} {tolPpm : Nat} {cfg : EndpointConfig}
    {log : List (HostEv M)} {cs : Nat → List (Inc M)}
    (hreads : HostReads cfgOf secret tolPpm cfg log cs cookies)
    {nm : Nat} {inc : Inc M} {t : Nat}
    (hmem : nm ∈ names log) (hinc : inc ∈ cs nm)
    (ht : ∀ e ∈ log, ∀ ta, e.time = some ta → ta ≤ t) :
    ∀ e ∈ entries inc.log, e.time ≤ t := by
  exact TcpLayerTopRecoverable.entries_time_le_of_hostReads hreads ht hmem inc hinc

theorem finishedAckOkCalls_of_ended_of_ackDeadlinesOkCalls {Secret M : Type}
    {cfgOf : Secret → LocalConfig} {secret : Secret} {tolPpm : Nat}
    {net : Network} {l : List (CallsEv M)} {nm : Nat} {a : Agreed} {tr : List Event}
    (hvalid : ValidTraceUntimed cfgOf secret net tolPpm a tr)
    (hend : ended tr = true)
    (hack : AckDeadlinesOkCalls l nm a tr) :
    FinishedAckOkCalls l nm a tr := by
  intro i r hi hneeds
  have htaken : r.taken = true := by
    unfold needsAck at hneeds
    simp only [Bool.and_eq_true] at hneeds
    exact hneeds.1
  have hact_proc : r.d.action = .process := by
    unfold Rx.taken at htaken
    simp only [Bool.and_eq_true, beq_iff_eq] at htaken
    exact htaken.2
  have hilt : i < tr.length := (List.getElem?_eq_some_iff.mp hi).1
  set k := tr.length - 1 with hk_def
  have hklt : k < tr.length := by omega
  set e := tr[k]'hklt
  have hk_get : tr[k]? = some e := List.getElem?_eq_getElem hklt
  have hik : i < k := by
    by_contra hge
    have hik_eq : i = k := by omega
    have hsp : tr = tr.take i ++ [.received r] := by
      have h1 := (List.take_append_drop i tr).symm
      have hdr : tr.drop i = [.received r] := by
        rw [List.drop_eq_getElem_cons hilt]
        have hget : tr[i]'hilt = .received r :=
          Option.some.inj (by rwa [List.getElem?_eq_getElem hilt] at hi)
        rw [hget]
        have hnil : tr.drop (i + 1) = [] := List.drop_eq_nil_of_le (by omega)
        rw [hnil]
      rwa [hdr] at h1
    rw [hsp, ResetProgress.ended_append] at hend
    have hne_act : (RxAction.process == .reset || RxAction.process == .toListen || RxAction.process == .reopen) = false := by decide
    simp only [hact_proc, hne_act, Bool.or_false] at hend
    have hf : ended (tr.take i) = false := by
      rw [hsp] at hvalid
      exact Uniq.ended_prefix_false hvalid (by simp)
    rw [hf] at hend; cases hend
  have hend_k : ended (tr.take (k + 1)) = true := by
    rw [show k + 1 = tr.length by omega, List.take_length]; exact hend
  by_cases hlt : e.time < r.t + ackDelayMs
  · exact Or.inr ⟨k, e, hik, hk_get, Or.inl hlt, hend_k⟩
  · rcases hack i k r hik hi hneeds ⟨e, hk_get, by omega⟩ with
      ⟨k', tx, hik', _, hk', hkt', hacks'⟩ | hdef
    · exact Or.inl ⟨k', tx, hik', hk', Or.inl hkt', hacks'⟩
    · exact Or.inr ⟨k, e, hik, hk_get, Or.inr hdef, hend_k⟩

theorem latest_append_const {receiveBytes : Nat → Usize} {key : Std.Array U8 32#usize}
    (l es : List (CallsEv Msg)) (now : U64) (hne : es ≠ [])
    (ht : ∀ e ∈ es, e.time = some ((tcpHostForm receiveBytes deviceMtu key (tcpCookieTags cookieKey)).clock l now)) :
    (tcpHostForm receiveBytes deviceMtu key (tcpCookieTags cookieKey)).latest (l ++ es) =
      (tcpHostForm receiveBytes deviceMtu key (tcpCookieTags cookieKey)).clock l now := by
  let r := tcpHostForm receiveBytes deviceMtu key (tcpCookieTags cookieKey)
  have hlat_app : ∀ a b : List (CallsEv Msg), r.latest (a ++ b) = max (r.latest a) (r.latest b) := by
    intro a b
    induction a with
    | nil => simp [Rfc.latest]
    | cons x rest ih => simp only [List.cons_append, Rfc.latest, ih, Nat.max_assoc]
  have hlat_es : ∀ xs : List (CallsEv Msg), xs ≠ [] → (∀ e ∈ xs, e.time = some (r.clock l now)) →
      r.latest xs = r.clock l now := by
    intro xs
    induction xs with
    | nil => intro h; exact absurd rfl h
    | cons x rest ih =>
      intro _ hall
      have hx : r.time x = some (r.clock l now) := hall x List.mem_cons_self
      cases rest with
      | nil => simp [Rfc.latest, hx]
      | cons y ys =>
        have hr := ih (by simp) (fun e he => hall e (List.mem_cons_of_mem _ he))
        change max ((r.time x).getD 0) (r.latest (y :: ys)) = r.clock l now
        rw [hx, hr]; simp
  rw [hlat_app, hlat_es es hne ht]
  exact Nat.max_eq_right (Nat.le_max_right (callTime now) (r.latest l))

theorem nonDecreasing_append2 {l : List (CallsEv Msg)} {e1 e2 : CallsEv Msg}
    {receiveBytes : Nat → Usize} {key : Std.Array U8 32#usize} {t : Nat}
    (hnd : NonDecreasing l)
    (ht1 : e1.time = some t) (ht2 : e2.time = some t)
    (hle : (tcpHostForm receiveBytes deviceMtu key (tcpCookieTags cookieKey)).latest l ≤ t) :
    NonDecreasing (l ++ [e1, e2]) := by
  have h1 : NonDecreasing (l ++ [e1]) := nonDecreasing_snoc_ev hnd ht1 hle
  have hsp : l ++ [e1, e2] = (l ++ [e1]) ++ [e2] := by simp
  rw [hsp]
  have hlat1 : (tcpHostForm receiveBytes deviceMtu key (tcpCookieTags cookieKey)).latest (l ++ [e1]) ≤ t := by
    have hlat_app : ∀ a b : List (CallsEv Msg),
        (tcpHostForm receiveBytes deviceMtu key (tcpCookieTags cookieKey)).latest (a ++ b) =
        max ((tcpHostForm receiveBytes deviceMtu key (tcpCookieTags cookieKey)).latest a) ((tcpHostForm receiveBytes deviceMtu key (tcpCookieTags cookieKey)).latest b) := by
      intro a b; induction a with
      | nil => simp [Rfc.latest]
      | cons x rest ih => simp only [List.cons_append, Rfc.latest, ih, Nat.max_assoc]
    rw [hlat_app]
    have hs : (tcpHostForm receiveBytes deviceMtu key (tcpCookieTags cookieKey)).latest [e1] = t := by
      have : (tcpHostForm receiveBytes deviceMtu key (tcpCookieTags cookieKey)).time e1 = some t := ht1
      simp [Rfc.latest, this]
    rw [hs]; omega
  exact nonDecreasing_snoc_ev h1 ht2 hlat1

theorem sum_range_append2 {M : Type}
    (tr : List (Entry M)) (e1 e2 : Entry M) (i : Nat) (hi : i < tr.length)
    (g1 g2 : Nat → Nat)
    (h1 : g1 tr.length = 0) (h2 : g1 (tr.length + 1) = 0)
    (hagree : ∀ k, k < tr.length → g1 k = g2 k) :
    (((List.range (tr ++ [e1, e2]).length).filter
        (fun k => i < k ∧ k ≤ (tr ++ [e1, e2]).length - 1)).map g1).sum =
    (((List.range tr.length).filter (fun k => i < k ∧ k ≤ tr.length - 1)).map g2).sum := by
  have hlen : (tr ++ [e1, e2]).length = tr.length + 2 := by simp
  have hrange2 : List.range (tr.length + 2) = List.range tr.length ++ [tr.length, tr.length + 1] := by
    rw [show tr.length + 2 = (tr.length + 1) + 1 from rfl, List.range_succ, List.range_succ, List.append_assoc]; rfl
  rw [hlen, hrange2, List.filter_append, List.map_append, List.sum_append]
  have hc1 : decide (i < tr.length ∧ tr.length ≤ tr.length + 2 - 1) = true := by simp; omega
  have hc2 : decide (i < tr.length + 1 ∧ tr.length + 1 ≤ tr.length + 2 - 1) = true := by simp; omega
  have htail : (([tr.length, tr.length + 1].filter (fun k => decide (i < k ∧ k ≤ tr.length + 2 - 1))).map g1).sum = 0 := by
    simp only [List.filter_cons, hc1, hc2, ↓reduceIte, List.filter_nil, List.map_cons, List.map_nil,
      h1, h2, List.sum_cons, List.sum_nil]
    rfl
  rw [htail, Nat.add_zero]
  congr 1
  have hfeq : (List.range tr.length).filter (fun k => decide (i < k ∧ k ≤ tr.length + 2 - 1)) =
      (List.range tr.length).filter (fun k => decide (i < k ∧ k ≤ tr.length - 1)) := by
    apply List.filter_congr; intro k hk
    have hklt := List.mem_range.mp hk
    simp only [decide_eq_decide]; omega
  rw [hfeq]
  apply List.map_congr_left; intro k hk
  exact hagree k (List.mem_range.mp (List.mem_filter.mp hk).1)

theorem maxSmss_append2_icmp_report {M : Type}
    (tr : List (Entry M)) (t : Nat) (ie : IcmpError M) (r : Report)
    (i : Nat) (hi : i < tr.length) :
    let tr' := tr ++ [.icmp t ie, .report t r]
    maxSmssInRange tr' i (tr'.length - 1) = maxSmssInRange tr i (tr.length - 1) := by
  dsimp only
  have hlen : (tr ++ [Entry.icmp t ie, Entry.report t r]).length = tr.length + 2 := by simp
  have hrange2 : List.range (tr.length + 2) = List.range tr.length ++ [tr.length, tr.length + 1] := by
    rw [show tr.length + 2 = (tr.length + 1) + 1 from rfl, List.range_succ, List.range_succ, List.append_assoc]; rfl
  unfold maxSmssInRange
  rw [hlen, hrange2, List.filter_append, List.filterMap_append]
  have hc1 : decide (i < tr.length ∧ tr.length ≤ tr.length + 2 - 1) = true := by simp; omega
  have hc2 : decide (i < tr.length + 1 ∧ tr.length + 1 ≤ tr.length + 2 - 1) = true := by simp; omega
  simp only [List.filter_cons, hc1, hc2, ↓reduceIte, List.filter_nil, List.filterMap_cons,
    List.filterMap_nil, getElem?_append2_eq1, getElem?_append2_eq2, List.append_nil]
  have hfeq : (List.range tr.length).filter (fun k => decide (i < k ∧ k ≤ tr.length + 2 - 1)) =
      (List.range tr.length).filter (fun k => decide (i < k ∧ k ≤ tr.length - 1)) := by
    apply List.filter_congr; intro k hk
    have hklt := List.mem_range.mp hk
    simp only [decide_eq_decide]; omega
  rw [hfeq]
  congr 1
  apply List.filterMap_congr; intro k hk
  have hklt := List.mem_range.mp (List.mem_filter.mp hk).1
  rw [getElem?_append2_lt hklt]

theorem maxSmss_append2_icmp_cong_ge {M : Type}
    (tr : List (Entry M)) (t : Nat) (ie : IcmpError M) (c : CongestionVars)
    (i : Nat) (hi : i < tr.length) :
    let tr' := tr ++ [.icmp t ie, .congestion t c]
    maxSmssInRange tr i (tr.length - 1) ≤ maxSmssInRange tr' i (tr'.length - 1) := by
  dsimp only
  have hlen : (tr ++ [Entry.icmp t ie, Entry.congestion t c]).length = tr.length + 2 := by simp
  have hrange2 : List.range (tr.length + 2) = List.range tr.length ++ [tr.length, tr.length + 1] := by
    rw [show tr.length + 2 = (tr.length + 1) + 1 from rfl, List.range_succ, List.range_succ, List.append_assoc]; rfl
  unfold maxSmssInRange
  rw [hlen, hrange2, List.filter_append, List.filterMap_append]
  have hc1 : decide (i < tr.length ∧ tr.length ≤ tr.length + 2 - 1) = true := by simp; omega
  have hc2 : decide (i < tr.length + 1 ∧ tr.length + 1 ≤ tr.length + 2 - 1) = true := by simp; omega
  simp only [List.filter_cons, hc1, hc2, ↓reduceIte, List.filter_nil, List.filterMap_cons,
    List.filterMap_nil, getElem?_append2_eq1, getElem?_append2_eq2]
  have hfeq : (List.range tr.length).filter (fun k => decide (i < k ∧ k ≤ tr.length + 2 - 1)) =
      (List.range tr.length).filter (fun k => decide (i < k ∧ k ≤ tr.length - 1)) := by
    apply List.filter_congr; intro k hk
    have hklt := List.mem_range.mp hk
    simp only [decide_eq_decide]; omega
  rw [hfeq, List.foldl_append]
  refine Nat.le_trans ?_ (Nat.le_max_left _ _)
  apply Nat.le_of_eq
  congr 1
  symm
  apply List.filterMap_congr; intro k hk
  have hklt := List.mem_range.mp (List.mem_filter.mp hk).1
  rw [getElem?_append2_lt hklt]

theorem outstanding_una_of_snd_sync {a : Agreed} {p : List Event} {iss una max : U64}
    (hiss : (sndState a p).iss = some (UInt32.ofNat iss.val))
    (huna : (sndState a p).una = UInt32.ofNat una.val)
    (hnxt : (sndState a p).nxt = UInt32.ofNat max.val)
    (hlt : una.val < max.val) (hdiff : max.val - una.val ≤ 1073741826) :
    outstanding (sndState a p) (UInt32.ofNat una.val) = true := by
  unfold outstanding inRange32
  rw [hiss, huna, hnxt]
  have hdist0 : SerialArithmetic.distance SerialArithmetic.tcpBits
      (UInt32.ofNat una.val).toNat (UInt32.ofNat una.val).toNat = some 0 := by
    unfold SerialArithmetic.distance
    have hv : SerialArithmetic.Valid SerialArithmetic.tcpBits (UInt32.ofNat una.val).toNat :=
      ⟨by decide, (UInt32.ofNat una.val).toNat_lt⟩
    rw [ite_eq_left ⟨hv, hv⟩]
    simp [SerialArithmetic.modulus, SerialArithmetic.tcpBits]
  rw [hdist0]
  simp only [Option.isSome_some, Bool.true_and, Option.any_some, decide_eq_true_eq]
  have hsub : (UInt32.ofNat max.val - UInt32.ofNat una.val).toNat = max.val - una.val := by
    rw [UInt32.toNat_sub]
    change (2 ^ 32 - una.val % 2 ^ 32 + max.val % 2 ^ 32) % 2 ^ 32 = max.val - una.val
    omega
  rw [hsub]; omega

private theorem takeWhile_append_head_false {α : Type} (p : α → Bool) (xs ys : List α) (e : α)
    (he : p e = false) :
    (xs ++ (e :: ys)).takeWhile p = xs.takeWhile p := by
  induction xs with
  | nil => simp [List.takeWhile, he]
  | cons x rest ih =>
    simp only [List.cons_append, List.takeWhile]
    cases p x <;> simp [ih]

theorem rtoAtReaction_append2_icmp {M : Type} (p : RtoProfile) (a : Agreed)
    (tr : List (Entry M)) (t : Nat) (ie : IcmpError M) (e2 : Entry M)
    (i : Nat) (hi : i < tr.length) :
    rtoAtReaction p a (tr ++ [.icmp t ie, e2]) i = rtoAtReaction p a tr i := by
  unfold rtoAtReaction reactionEnd
  dsimp only
  have hd : (tr ++ [Entry.icmp t ie, e2]).drop (i + 1) = tr.drop (i + 1) ++ [Entry.icmp t ie, e2] :=
    List.drop_append_of_le_length (by omega)
  rw [hd, takeWhile_append_head_false Entry.isReaction _ [e2] (.icmp t ie) rfl]
  have htw_le : ((tr.drop (i + 1)).takeWhile Entry.isReaction).length ≤ (tr.drop (i + 1)).length := by
    generalize tr.drop (i + 1) = ys
    induction ys with
    | nil => simp
    | cons y rest ih => cases h : Entry.isReaction y <;> simp [List.takeWhile, h]; omega
  have hle : i + 1 + ((tr.drop (i + 1)).takeWhile Entry.isReaction).length ≤ tr.length := by
    simp only [List.length_drop] at htw_le; omega
  rw [List.take_append_of_le_length hle]

theorem listenCarried_append2_icmp_report_of_ne_start {M : Type} (a : Agreed) (xs : List (Ev M))
    (t : Nat) (ie : IcmpError M) (r : Report)
    (hne : phase a (proj (entries xs)) ≠ .start) :
    listenCarried a (xs ++ [Ev.entry (Entry.icmp t ie), Ev.entry (Entry.report t r)]) = listenCarried a xs := by
  have hp1 : proj (entries (xs ++ [Ev.entry (Entry.icmp t ie)])) = proj (entries xs) := by
    rw [TcpLayerTopRecoverable.entries_append]; simp [entries, proj, Entry.event?]
  have hp2 : proj (entries (xs ++ [Ev.entry (Entry.icmp t ie), Ev.entry (Entry.report t r)])) = proj (entries xs) := by
    rw [entries_append2_icmp_report, proj_append2_icmp_report]
  have split : xs ++ [Ev.entry (.icmp t ie), Ev.entry (.report t r)] =
      (xs ++ [Ev.entry (.icmp t ie)]) ++ [Ev.entry (.report t r)] := by simp
  have hsp : startPrefix a (xs ++ [Ev.entry (.icmp t ie), Ev.entry (.report t r)]) = startPrefix a xs := by
    rw [split, Uniq.startPrefix_snoc _ _ _ (by rwa [← split, hp2]),
      Uniq.startPrefix_snoc _ _ _ (by rwa [hp1])]
  unfold listenCarried; dsimp only; rw [hsp]
  have hpre_le : (startPrefix a xs).length ≤ xs.length :=
    Uniq.startPrefix_length_le a xs
  rw [List.drop_append_of_le_length hpre_le, List.filter_append]
  simp

theorem incReopens_append2_same_proto {Secret M : Type}
    {cfgOf : Secret → LocalConfig} {secret : Secret} {tolPpm : Nat}
    (init : List (Inc M)) (inc : Inc M) (e1 e2 : Ev M)
    (hproto : ({ inc with own := inc.own ++ [e1, e2] } : Inc M).proto = inc.proto)
    (h : IncReopens cfgOf secret tolPpm (init ++ [inc])) :
    IncReopens cfgOf secret tolPpm (init ++ [{ inc with own := inc.own ++ [e1, e2] }]) := by
  let inc' : Inc M := { inc with own := inc.own ++ [e1, e2] }
  have hres_eq : ∀ rest : List (Conn M),
      proj (entries (resumedOwn (rest ++ [inc'.toConn]))) =
      proj (entries (resumedOwn (rest ++ [inc.toConn]))) := by
    intro rest
    cases rest with
    | nil =>
      cases hs : inc.start with
      | resumed _ =>
        simp only [List.nil_append, resumedOwn, inc', Inc.toConn, hs, Start.isResumed, ↓reduceIte]
        have heq1 : proj (entries (inc.carried ++ (inc.own ++ [e1, e2]))) =
            proj (entries (inc.carried ++ inc.own)) := hproto
        have hcar : proj (entries (inc.carried ++ (inc.own ++ [e1, e2]))) =
            proj (entries inc.carried) ++ proj (entries (inc.own ++ [e1, e2])) := by
          rw [TcpLayerTopRecoverable.entries_append, proj, List.filterMap_append]; rfl
        have hcar2 : proj (entries (inc.carried ++ inc.own)) =
            proj (entries inc.carried) ++ proj (entries inc.own) := by
          rw [TcpLayerTopRecoverable.entries_append, proj, List.filterMap_append]; rfl
        rw [hcar, hcar2] at heq1
        exact List.append_cancel_left heq1
      | _ => simp [resumedOwn, inc', Inc.toConn, hs, Start.isResumed]
    | cons a ds => rfl
  induction init with
  | nil => trivial
  | cons a rest ih =>
    cases rest with
    | nil =>
      simp only [List.cons_append, List.nil_append, IncReopens] at h ⊢
      refine ⟨fun hre net hnet => ?_, trivial⟩
      simpa [inc', hproto] using h.1 hre net hnet
    | cons b ds =>
      simp only [List.cons_append, IncReopens] at h ⊢
      refine ⟨fun hre net hnet => ?_, ih h.2⟩
      have h0 := h.1 hre net hnet
      rw [List.map_append, List.map_singleton] at h0 ⊢
      simpa [inc', hres_eq (ds.map Inc.toConn)] using h0

end TcpLayerTopHandshakeArriveIcmp
