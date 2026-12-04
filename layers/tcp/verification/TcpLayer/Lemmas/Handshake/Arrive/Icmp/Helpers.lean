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
set_option linter.unusedSimpArgs false

namespace TcpLayerTopHandshakeArriveIcmp
open TcpLayerScoreboard (ok_inj)

/-! ## Pure helpers for entry times, `caSum`, `IncReopens`, and `HostCalls` -/

private theorem mem_entries_time_icmp {M : Type} : ∀ (xs : List (Ev M)) (e : Entry M),
    e ∈ entries xs → ∃ x ∈ xs, x.time = some e.time
  | [], _, h => by simp [entries] at h
  | .entry ent :: rest, e, h => by
    simp only [entries, List.mem_cons] at h
    rcases h with rfl | hr
    · exact ⟨.entry e, List.mem_cons_self, rfl⟩
    · obtain ⟨x, hx, hxt⟩ := mem_entries_time_icmp rest e hr
      exact ⟨x, List.mem_cons_of_mem _ hx, hxt⟩
  | .dropped _ _ _ :: rest, e, h => by
    simp only [entries] at h
    obtain ⟨x, hx, hxt⟩ := mem_entries_time_icmp rest e h
    exact ⟨x, List.mem_cons_of_mem _ hx, hxt⟩
  | .reset t0 s0 e0 :: rest, e, h => by
    simp only [entries, List.mem_cons] at h
    rcases h with rfl | hr
    · exact ⟨.reset t0 s0 e0, List.mem_cons_self, rfl⟩
    · obtain ⟨x, hx, hxt⟩ := mem_entries_time_icmp rest e hr
      exact ⟨x, List.mem_cons_of_mem _ hx, hxt⟩

private theorem mem_proj_time_icmp {M : Type} : ∀ (tr : List (Entry M)) (ev : Event),
    ev ∈ proj tr → ∃ e ∈ tr, e.time = ev.time
  | [], _, h => by simp [proj] at h
  | e :: rest, ev, h => by
    simp only [proj, List.filterMap_cons] at h
    cases he : e.event? with
    | none =>
      rw [he] at h
      obtain ⟨e', he', ht⟩ := mem_proj_time_icmp rest ev h
      exact ⟨e', List.mem_cons_of_mem _ he', ht⟩
    | some ev0 =>
      rw [he] at h
      rcases List.mem_cons.mp h with rfl | hr
      · refine ⟨e, List.mem_cons_self, ?_⟩
        cases e with
        | wire _ | sent _ _ | received _ _ => simp [Entry.event?] at he; subst he; rfl
        | user t c => cases c <;> simp [Entry.event?] at he; subst he; rfl
        | _ => simp [Entry.event?] at he
      · obtain ⟨e', he', ht⟩ := mem_proj_time_icmp rest ev hr
        exact ⟨e', List.mem_cons_of_mem _ he', ht⟩

theorem inc_entries_time_le {Secret M : Type}
    {cfgOf : Secret → LocalConfig} {secret : Secret} {tolPpm : Nat} {cfg : EndpointConfig}
    {log : List (HostEv M)} {cs : Nat → List (Inc M)}
    (hreads : HostReads cfgOf secret tolPpm cfg log cs)
    {nm : Nat} {inc : Inc M} {t : Nat}
    (hmem : nm ∈ names log) (hinc : inc ∈ cs nm)
    (ht : ∀ e ∈ log, ∀ ta, e.time = some ta → ta ≤ t) :
    ∀ e ∈ entries inc.log, e.time ≤ t := by
  have hrec := hreads.1 nm hmem
  have hflat : (cs nm |>.map fun c => c.own).flatten = (subLog nm log).map Tagged.ev :=
    hrec.2.2.2.2.2.1.symm
  have hown_le : ∀ c ∈ cs nm, ∀ x ∈ c.own, ∀ ta, x.time = some ta → ta ≤ t := by
    intro c hc x hx ta hta
    have hx_flat : x ∈ (cs nm |>.map fun c => c.own).flatten :=
      List.mem_flatten.mpr ⟨c.own, List.mem_map.mpr ⟨c, hc, rfl⟩, hx⟩
    rw [hflat] at hx_flat
    obtain ⟨tg, htg, rfl⟩ := List.mem_map.mp hx_flat
    exact ht (.conn nm tg) (mem_conn_of_mem_subLog htg) ta (by simpa [HostEv.time] using hta)
  have hcar_le : ∀ (cs0 : List (Inc M)) (before : Option (Conn M)),
      (∀ b, before = some b → ∀ x ∈ b.log, ∀ ta, x.time = some ta → ta ≤ t) →
      Linked before (cs0.map Inc.toConn) →
      IncReopens cfgOf secret tolPpm cs0 →
      (∀ c ∈ cs0, c.Ok cfgOf secret tolPpm cfg) →
      (∀ c ∈ cs0, ∀ x ∈ c.own, ∀ ta, x.time = some ta → ta ≤ t) →
      (∀ a rest, cs0 = a :: rest → ∀ x ∈ a.carried, ∀ ta, x.time = some ta → ta ≤ t) →
      ∀ c ∈ cs0, ∀ x ∈ c.log, ∀ ta, x.time = some ta → ta ≤ t := by
    intro cs0
    induction cs0 with
    | nil => intro _ _ _ _ _ _ _ _ hc; cases hc
    | cons a rest ih =>
      intro before hbef hlink hreop hok hown ha_car c hc x hx ta hta
      have ha_all : ∀ y ∈ a.log, ∀ tb, y.time = some tb → tb ≤ t := by
        intro y hy tb htb
        rcases List.mem_append.mp hy with h1 | h2
        · exact ha_car a rest rfl y h1 tb htb
        · exact hown a List.mem_cons_self y h2 tb htb
      rcases List.mem_cons.mp hc with rfl | hrest
      · exact ha_all x hx ta hta
      · cases rest with
        | nil => cases hrest
        | cons d ds =>
          simp only [List.map_cons, Linked] at hlink
          simp only [IncReopens] at hreop
          have hd_car : ∀ y ∈ d.carried, ∀ tb, y.time = some tb → tb ≤ t := by
            obtain ⟨-, -, hfol⟩ := hlink.1
            cases hst : d.start with
            | fresh => rw [hst] at hfol; intro y hy; rw [hfol] at hy; cases hy
            | listen =>
              rw [hst] at hfol; intro y hy tb htb
              rw [hfol] at hy; unfold listenCarried at hy
              rcases List.mem_append.mp hy with hpre | hdrop
              · exact ha_all y (List.mem_of_mem_take hpre) tb htb
              · exact ha_all y (List.mem_of_mem_drop (List.mem_filter.mp hdrop).1) tb htb
            | resumed =>
              rw [hst] at hfol; obtain ⟨b, hbeq, hdrop, -⟩ := hfol
              intro y hy tb htb; rw [hdrop] at hy
              rcases List.mem_append.mp hy with old | setting
              · exact hbef b hbeq y (List.mem_of_mem_dropLast old) tb htb
              · exact hown a List.mem_cons_self y (List.mem_filter.mp setting).1 tb htb
            | reopened =>
              rw [hst] at hfol
              obtain ⟨x0, y0, m0, -, _, hd_eq⟩ := hfol
              intro y hy tb htb
              rw [hd_eq] at hy
              rcases List.mem_append.mp hy with setting | offered
              · exact ha_all y (List.mem_filter.mp setting).1 tb htb
              obtain rfl := List.mem_singleton.mp offered
              obtain ⟨net, hnet, -, -⟩ := hok a List.mem_cons_self
              have hre := hreop.1 hst net hnet
              obtain ⟨x1, y1, tail, hx1_last, -, hd_proto, hy1_t, -, -⟩ := hre.2.2.1
              have hy0_eq : y1 = y0 := by
                have hdp : d.proto = .received y0 :: proj (entries d.own) := by
                  show proj (entries (d.carried ++ d.own)) = _
                  rw [hd_eq, Uniq.entries_append, Uniq.proj_append, reopenCarried_proj]
                  rfl
                rw [hdp] at hd_proto
                exact Event.received.inj (List.cons.inj hd_proto).1.symm
              subst hy0_eq
              have hx1_mem : Event.received x1 ∈ a.proto := List.mem_of_getLast? hx1_last
              obtain ⟨e1, he1, he1_t⟩ := mem_proj_time_icmp (entries a.log) (.received x1) hx1_mem
              obtain ⟨z1, hz1, hz1_t⟩ := mem_entries_time_icmp a.log e1 he1
              have htb_eq : tb = y1.t := by
                simp only [Ev.time, Entry.time, Option.some.injEq] at htb; exact htb.symm
              change e1.time = x1.t at he1_t
              rw [htb_eq, hy1_t]
              exact ha_all z1 hz1 x1.t (by rw [← he1_t]; exact hz1_t)
          exact ih (some a.toConn) (fun b hb => by cases hb; exact ha_all)
            hlink.2 hreop.2 (fun u hu => hok u (List.mem_cons_of_mem _ hu))
            (fun u hu => hown u (List.mem_cons_of_mem _ hu))
            (fun u vs huv => by cases huv; exact hd_car) c hrest x hx ta hta
  have ha_car0 : ∀ a rest, cs nm = a :: rest → ∀ x ∈ a.carried, ∀ ta, x.time = some ta → ta ≤ t := by
    intro a rest heq x hx
    obtain ⟨c0, r0, hc0, -, hcr⟩ := hrec.1
    rw [heq] at hc0; cases hc0; rw [hcr] at hx; cases hx
  have hall := hcar_le (cs nm) none (fun _ h => by cases h) hrec.2.1 hrec.2.2.2.1
    hrec.2.2.2.2.2.2.2.2 hown_le ha_car0 inc hinc
  intro e he
  obtain ⟨x, hx, hxt⟩ := mem_entries_time_icmp inc.log e he
  exact hall x hx e.time hxt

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

theorem latest_append_const {receiveBytes : Usize} {key : Std.Array U8 32#usize}
    (l es : List (CallsEv Msg)) (now : U64) (hne : es ≠ [])
    (ht : ∀ e ∈ es, e.time = some ((tcpHostForm receiveBytes key).clock l now)) :
    (tcpHostForm receiveBytes key).latest (l ++ es) =
      (tcpHostForm receiveBytes key).clock l now := by
  let r := tcpHostForm receiveBytes key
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
    {receiveBytes : Usize} {key : Std.Array U8 32#usize} {t : Nat}
    (hnd : NonDecreasing l)
    (ht1 : e1.time = some t) (ht2 : e2.time = some t)
    (hle : (tcpHostForm receiveBytes key).latest l ≤ t) :
    NonDecreasing (l ++ [e1, e2]) := by
  have h1 : NonDecreasing (l ++ [e1]) := nonDecreasing_snoc_ev hnd ht1 hle
  have hsp : l ++ [e1, e2] = (l ++ [e1]) ++ [e2] := by simp
  rw [hsp]
  have hlat1 : (tcpHostForm receiveBytes key).latest (l ++ [e1]) ≤ t := by
    have hlat_app : ∀ a b : List (CallsEv Msg),
        (tcpHostForm receiveBytes key).latest (a ++ b) =
        max ((tcpHostForm receiveBytes key).latest a) ((tcpHostForm receiveBytes key).latest b) := by
      intro a b; induction a with
      | nil => simp [Rfc.latest]
      | cons x rest ih => simp only [List.cons_append, Rfc.latest, ih, Nat.max_assoc]
    rw [hlat_app]
    have hs : (tcpHostForm receiveBytes key).latest [e1] = t := by
      have : (tcpHostForm receiveBytes key).time e1 = some t := ht1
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
  have hsp : startPrefix a (xs ++ [Ev.entry (Entry.icmp t ie), Ev.entry (Entry.report t r)]) = startPrefix a xs := by
    unfold startPrefix
    have hlen : (xs ++ [Ev.entry (Entry.icmp t ie), Ev.entry (Entry.report t r)]).length + 1 =
        ((xs.length + 1) + 1) + 1 := by simp
    rw [hlen, List.range_succ, List.range_succ, List.filter_append, List.filter_append]
    have hne_b : (phase a (proj (entries xs)) == .start) = false := beq_eq_false_iff_ne.mpr hne
    have hf1 : (phase a (proj (entries ((xs ++ [Ev.entry (Entry.icmp t ie), Ev.entry (Entry.report t r)]).take (xs.length + 1)))) == .start) = false := by
      have htk : (xs ++ [Ev.entry (Entry.icmp t ie), Ev.entry (Entry.report t r)]).take (xs.length + 1) =
          xs ++ [Ev.entry (Entry.icmp t ie)] := by rw [List.take_append]; simp
      rw [htk, hp1, hne_b]
    have hf2 : (phase a (proj (entries ((xs ++ [Ev.entry (Entry.icmp t ie), Ev.entry (Entry.report t r)]).take (xs.length + 2)))) == .start) = false := by
      rw [List.take_of_length_le (by simp), hp2, hne_b]
    have hfc : (List.range (xs.length + 1)).filter
        (fun n => phase a (proj (entries ((xs ++ [Ev.entry (Entry.icmp t ie), Ev.entry (Entry.report t r)]).take n))) == .start) =
        (List.range (xs.length + 1)).filter
        (fun n => phase a (proj (entries (xs.take n))) == .start) := by
      apply List.filter_congr; intro n hn
      have hle : n ≤ xs.length := Nat.lt_succ_iff.mp (List.mem_range.mp hn)
      rw [List.take_append_of_le_length hle]
    rw [hfc]
    simp only [List.filter_cons, hf1, hf2, Bool.false_eq_true, ↓reduceIte, List.filter_nil, List.append_nil]
    set flt := (List.range (xs.length + 1)).filter (fun n => phase a (proj (entries (xs.take n))) == .start)
    have hk_le : flt.getLast?.getD 0 ≤ xs.length := by
      cases hgl : flt.getLast? with
      | none => simp
      | some k => exact Nat.lt_succ_iff.mp (List.mem_range.mp (List.mem_filter.mp (List.mem_of_getLast? hgl)).1)
    rw [List.take_append_of_le_length hk_le]
  unfold listenCarried; dsimp only; rw [hsp]
  have hpre_le : (startPrefix a xs).length ≤ xs.length := by unfold startPrefix; simp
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
