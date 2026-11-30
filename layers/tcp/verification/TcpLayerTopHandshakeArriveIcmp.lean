import TcpLayerTopHandshakeIcmpSpecs
import TcpLayerTopRowsInvPlusKit

/-! # Phase 1 (`Handshake`): Complete `ArriveObl` for ICMP errors (`.Upward (.Error p e)`)

Proves the matched branches of `Tcp.report` and `icmp.Conn.icmp_error` for
`ArriveObl mem laws config key s l h now (.Upward (.Error p e))`:
* Matched row that keeps the error without a report: Source Quench, a quoted
  sequence outside SND.UNA..SND.NXT, or an in-flight hard or soft error with
  `settings.reports = .Off` (`arrive_icmp_matched_quiet`), via the selected
  record's own `[.host (.conn nm ⟨some inc.pair, none, .entry (.icmp t ie)⟩)]`,
* Matched row with `settings.reports = .On` (soft or non-opening hard, in-flight) via
  `[.host (.conn nm ⟨some inc.pair, none, .entry (.icmp t ie)⟩), .queueReport nm t r]`
  (`arrive_icmp_report_on`),
* Matched `TooBig` lowering `congestion.mss` on an established row while the RFC
  path limit stays (`arrive_icmp_path_mtu_cong`, given the matched record's RFC
  path feedback and SMSS cap as `hpath`), via
  `[.host (.conn nm .icmp), .host (.conn nm .congestion)]`.
Unmatched errors are `arrive_icmp_unmatched_with`; the opening close and the dispatcher
are in `TcpLayerTopHandshakeArriveIcmpEnd`.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerAcceptable (ok_of_spec lift_seq_spec)
open TcpLayerTopInv TcpLayerTopAssembly
open TcpLayerTopHandshakeSpecs
open TcpLayerTopHandshakeRowSpecs
open TcpLayerTopHandshakeConnSpecs
open TcpLayerTopHandshakeHostSpecs
open TcpLayerTopHandshakeArriveBase
open TcpLayerTopHandshakeHostLog
open TcpLayerTopHandshakeSynSentSpecs
open TcpLayerTopHandshakeArriveDispatch
open TcpLayerTopHandshakeUserTrace
open TcpLayerTopHandshakeReclaim
open TcpLayerTopHandshakeIcmpTrace
open TcpLayerTopHandshakeIcmpSpecs
open TcpLayerTopRecoverable

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopHandshakeArriveIcmp

open TcpLayerScoreboard (ok_inj)

/-! ## Bridge: `Tcp.report` quoted 4-tuple & sequence number -> `icmpQuotedPair` / `quotedSeq` -/

theorem icmp_quoted_pair_and_seq
    (e : fictionet_interface_datagrams.Errored (Slice U8))
    (quoted orig : Slice U8) (_src _dst : fictionet_core.addresses.Address)
    (net : fictionet_proto_tcp.segment.Network) (v6 : Bool)
    (i7 i13 : U16) (quoted_seq : U32)
    (hcontrol : 2 ≤ (tcpErroredOf e).control.bytes.length)
    (h8 : 8 ≤ quoted.val.length)
    (hq_eq : quoted.val = if e.upper.val ≤ e.«end».val ∧ e.«end».val ≤ e.packet.val.length then
        e.packet.val.slice e.upper.val e.«end».val else [])
    (horig_full : 20 ≤ orig.val.length →
      e.start.val + 8 ≤ e.upper.val ∧ e.upper.val ≤ e.packet.val.length ∧
      orig.val = e.packet.val.slice (e.start.val + 8) e.upper.val ∧
      tcpOcts orig.val = (tcpErroredOf e).originalHeader)
    (hqe_len : 20 ≤ orig.val.length)
    (hqe_v4 : ∀ s d, net = .V4 s d →
      AddressesRoutes.decodeAddress false (((tcpOcts orig.val).drop 12).take 4 |>.map fun b => (⟨b.toBitVec⟩ : Wire.Byte)) = some (.v4 s.bv) ∧
      AddressesRoutes.decodeAddress false (((tcpOcts orig.val).drop 16).take 4 |>.map fun b => (⟨b.toBitVec⟩ : Wire.Byte)) = some (.v4 d.bv))
    (hqe_v6 : ∀ s d, net = .V6 s d →
      40 ≤ orig.val.length ∧
      AddressesRoutes.decodeAddress true (((tcpOcts orig.val).drop 8).take 16 |>.map fun b => (⟨b.toBitVec⟩ : Wire.Byte)) = some (.v6 s.bv) ∧
      AddressesRoutes.decodeAddress true (((tcpOcts orig.val).drop 24).take 16 |>.map fun b => (⟨b.toBitVec⟩ : Wire.Byte)) = some (.v6 d.bv))
    (hv6_eq : v6 = (tcpErroredOf e).ipv6)
    (hv6_net : v6 = quotedNetworkIpv6 net)
    (hv6_orig : v6 = decide (byteAt (tcpOcts orig.val) 0 / 16 = 6))
    (hi7 : i7.val = (quoted.val[0]'(by omega)).val * 256 + (quoted.val[1]'(by omega)).val)
    (hi13 : i13.val = (quoted.val[2]'(by omega)).val * 256 + (quoted.val[3]'(by omega)).val)
    (hqseq : quoted_seq.val =
      ((quoted.val[4]'(by omega)).val * 256 + (quoted.val[5]'(by omega)).val) * 65536 +
      ((quoted.val[6]'(by omega)).val * 256 + (quoted.val[7]'(by omega)).val)) :
    icmpQuotedPair (tcpErroredOf e) = some (endsToPair { network := net, local_port := i7, remote_port := i13 }) ∧
    (tcpErroredOf e).quotedSeq = some (UInt32.ofNat quoted_seq.val) := by
  have hcond_q : e.upper.val ≤ e.«end».val ∧ e.«end».val ≤ e.packet.val.length := by
    by_contra hnc
    rw [ite_eq_right hnc] at hq_eq
    rw [hq_eq] at h8; simp at h8
  have hq_tcp : (tcpErroredOf e).quoted = tcpOcts quoted.val := by
    unfold tcpErroredOf; dsimp only
    rw [ite_eq_left ⟨hcond_q.1, by simpa [Slice.length] using hcond_q.2⟩, hq_eq, ite_eq_left hcond_q]
  have hq_len : (tcpErroredOf e).quoted.length = quoted.val.length := by
    rw [hq_tcp]; simp [tcpOcts]
  have horig_tcp : (tcpErroredOf e).originalHeader = tcpOcts orig.val :=
    (horig_full hqe_len).2.2.2.symm
  have horig_len : (tcpErroredOf e).originalHeader.length = orig.val.length := by
    rw [horig_tcp]; simp [tcpOcts]
  have hbe16_0 : be16At (tcpErroredOf e).quoted 0 = i7.val := by
    unfold be16At; rw [hq_tcp, byteAt_tcpOcts (by omega), byteAt_tcpOcts (by omega)]
    simp only [Nat.zero_add]; omega
  have hbe16_2 : be16At (tcpErroredOf e).quoted 2 = i13.val := by
    unfold be16At; rw [hq_tcp, byteAt_tcpOcts (by omega), byteAt_tcpOcts (by omega)]
    change (quoted.val[2]'(by omega)).val * 256 + (quoted.val[3]'(by omega)).val = i13.val; omega
  have hbe32_4 : be32At (tcpErroredOf e).quoted 4 = quoted_seq.val := by
    unfold be32At be16At
    rw [hq_tcp, byteAt_tcpOcts (by omega), byteAt_tcpOcts (by omega),
        byteAt_tcpOcts (by omega), byteAt_tcpOcts (by omega)]
    change ((quoted.val[4]'(by omega)).val * 256 + (quoted.val[5]'(by omega)).val) * 65536 +
      ((quoted.val[6]'(by omega)).val * 256 + (quoted.val[7]'(by omega)).val) = quoted_seq.val
    omega
  constructor
  · unfold icmpQuotedPair
    rw [ite_eq_left ⟨hcontrol, by omega, by rw [← hv6_eq, horig_tcp, hv6_orig]⟩]
    rw [hbe16_0, hbe16_2, ← hv6_eq, hv6_net, horig_len, horig_tcp]
    cases net with
    | V4 s d =>
      obtain ⟨hs, hd⟩ := hqe_v4 s d rfl
      simp [hqe_len, ← List.map_take, ← List.map_drop, hs, hd, endsToPair, quotedNetworkIpv6]
    | V6 s d =>
      obtain ⟨h40, hs, hd⟩ := hqe_v6 s d rfl
      simp [h40, ← List.map_take, ← List.map_drop, hs, hd, endsToPair, quotedNetworkIpv6]
  · unfold IcmpError.quotedSeq
    rw [ite_eq_left (by omega : 8 ≤ (tcpErroredOf e).quoted.length), hbe32_4]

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
  exact Nat.max_eq_right (Nat.le_max_right now.val (r.latest l))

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

private theorem sum_range_append2 {M : Type}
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

private theorem maxSmss_append2_icmp_report {M : Type}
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

private theorem maxSmss_append2_icmp_cong_ge {M : Type}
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

private theorem outstanding_una_of_snd_sync {a : Agreed} {p : List Event} {iss una max : U64}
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

private theorem rtoAtReaction_append2_icmp {M : Type} (p : RtoProfile) (a : Agreed)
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

private theorem listenCarried_append2_icmp_report_of_ne_start {M : Type} (a : Agreed) (xs : List (Ev M))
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

private theorem incReopens_append2_same_proto {Secret M : Type}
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

/-! ## A lone matched `.icmp` entry: trace observers -/

private theorem proj_snoc_icmp {M : Type} (tr : List (Entry M)) (t : Nat) (err : IcmpError M) :
    proj (tr ++ [Entry.icmp t err]) = proj tr := by
  unfold proj; simp [List.filterMap_append, Entry.event?]

private theorem reactionEnd_snoc_icmp {M : Type} (tr : List (Entry M)) (t : Nat) (err : IcmpError M)
    {j : Nat} (hj : j < tr.length) :
    reactionEnd (tr ++ [Entry.icmp t err]) j = reactionEnd tr j := by
  unfold reactionEnd
  dsimp only
  rw [List.drop_append_of_le_length (by omega : j + 1 ≤ tr.length)]
  rw [takeWhile_append_false Entry.isReaction (tr.drop (j + 1)) (.icmp t err) rfl]

private theorem rtoAtReaction_snoc_icmp {M : Type} (p : RtoProfile) (a : Agreed)
    (tr : List (Entry M)) (t : Nat) (err : IcmpError M) {i : Nat} (hi : i < tr.length) :
    rtoAtReaction p a (tr ++ [Entry.icmp t err]) i = rtoAtReaction p a tr i := by
  unfold rtoAtReaction
  rw [reactionEnd_snoc_icmp tr t err hi, take_snoc_le tr _ (reactionEnd_le_length tr hi)]

private theorem icmpRangeFilterSnoc {n : Nat} {p : Nat → Bool} (hlast : p n = false) :
    (List.range (n + 1)).filter p = (List.range n).filter p := by
  rw [List.range_succ, List.filter_append]
  simp [hlast]

private theorem maxSmssInRange_snoc_icmp {M : Type} (tr : List (Entry M)) (t : Nat) (err : IcmpError M)
    {lo hi : Nat} (hhi : hi < tr.length) :
    maxSmssInRange (tr ++ [Entry.icmp t err]) lo hi = maxSmssInRange tr lo hi := by
  unfold maxSmssInRange
  simp only [List.length_append, List.length_singleton]
  have hfilt :
      (List.range (tr.length + 1)).filter (fun k => decide (lo < k ∧ k ≤ hi)) =
        (List.range tr.length).filter (fun k => decide (lo < k ∧ k ≤ hi)) :=
    icmpRangeFilterSnoc (by simp; omega)
  rw [hfilt]
  congr 1
  apply List.filterMap_congr
  intro k hk
  have hmem := List.mem_filter.mp hk
  have hklt : k < tr.length := List.mem_range.mp hmem.1
  rw [getElem?_snoc_lt hklt]

private theorem icmpForallPrefixesSnoc {α : Type} {P : List α × α → Prop} {xs : List α} {e : α}
    (hxs : ∀ pe ∈ prefixes xs, P pe) (he : P (xs, e)) :
    ∀ pe ∈ prefixes (xs ++ [e]), P pe := by
  intro pe hpe
  rw [prefixes_snoc, List.mem_append, List.mem_singleton] at hpe
  rcases hpe with h | rfl
  · exact hxs pe h
  · exact he

private theorem lastCall_snoc_icmp {M α : Type} (tr : List (Entry M)) (t : Nat)
    (err : IcmpError M) (f : UserCall → Option α) :
    lastCall (tr ++ [.icmp t err]) f = lastCall tr f := by
  unfold lastCall
  rw [List.reverse_append, List.filterMap_append]
  simp

private theorem entries_snoc_icmp {M : Type} (l : List (Ev M)) (t : Nat) (err : IcmpError M) :
    entries (l ++ [.entry (.icmp t err)]) = entries l ++ [.icmp t err] := by
  induction l with
  | nil => rfl
  | cons e rest ih => cases e <;> simp [entries, ih]

private theorem listening_snoc_icmp {M : Type} (tr : List (Entry M)) (t : Nat) (err : IcmpError M) :
    listening (tr ++ [.icmp t err]) = listening tr := by
  unfold listening
  rw [lastCall_snoc_icmp, proj_snoc_icmp]

private theorem listens_snoc_icmp {M : Type} (l : List (Ev M)) (t : Nat) (err : IcmpError M) :
    HostForm.listens (l ++ [.entry (.icmp t err)]) = HostForm.listens l := by
  unfold HostForm.listens
  rw [entries_snoc_icmp, lastCall_snoc_icmp]

private theorem connectionLive_snoc_icmp {M : Type} (a : Agreed) (tr : List (Entry M))
    (reopened : Bool) (t : Nat) (err : IcmpError M) :
    connectionLive a (tr ++ [.icmp t err]) reopened = connectionLive a tr reopened := by
  unfold connectionLive
  rw [proj_snoc_icmp, List.any_append]
  simp [Entry.openCall]

private theorem any_closeCall_snoc_icmp {M : Type} (tr : List (Entry M)) (t : Nat) (err : IcmpError M) :
    (tr ++ [Entry.icmp t err]).any Entry.closeCall = tr.any Entry.closeCall := by
  rw [List.any_append]; simp [Entry.closeCall]

private theorem any_abortCall_snoc_icmp {M : Type} (tr : List (Entry M)) (t : Nat) (err : IcmpError M) :
    (tr ++ [Entry.icmp t err]).any Entry.abortCall = tr.any Entry.abortCall := by
  rw [List.any_append]; simp [Entry.abortCall]

private theorem congestionNow_snoc_icmp {M : Type} (tr : List (Entry M)) (t : Nat) (err : IcmpError M) :
    congestionNow (tr ++ [.icmp t err]) = congestionNow tr := by
  unfold congestionNow
  rw [List.reverse_append, List.filterMap_append]
  simp

private theorem dupAcks_snoc_icmp {M : Type} (a : Agreed) (tr : List (Entry M)) (t : Nat)
    (err : IcmpError M) :
    dupAcks a (tr ++ [.icmp t err]) = dupAcks a tr := by
  unfold dupAcks
  rw [prefixes_snoc, List.foldl_append]
  rfl

private theorem inRecovery_snoc_icmp {M : Type} (a : Agreed) (tr : List (Entry M)) (t : Nat)
    (err : IcmpError M) :
    inRecovery a (tr ++ [.icmp t err]) = inRecovery a tr := by
  unfold inRecovery
  rw [prefixes_snoc, List.foldl_append]
  rfl

private theorem lossEpisode_snoc_icmp {M : Type} (a : Agreed) (tr : List (Entry M)) (t : Nat)
    (err : IcmpError M) :
    lossEpisode a (tr ++ [.icmp t err]) = lossEpisode a tr := by
  unfold lossEpisode
  rw [prefixes_snoc, List.foldl_append]
  rfl

private theorem sendStream_snoc_icmp {M : Type} (tr : List (Entry M)) (t : Nat) (err : IcmpError M) :
    sendStream (tr ++ [.icmp t err]) = sendStream tr := by
  unfold sendStream
  rw [List.filterMap_append]
  simp

private theorem receivedStream_snoc_icmp {M : Type} (tr : List (Entry M)) (t : Nat) (err : IcmpError M) :
    receivedStream (tr ++ [.icmp t err]) = receivedStream tr := by
  unfold receivedStream
  rw [List.filterMap_append]
  simp

private theorem written_snoc_icmp {M : Type} (tr : List (Entry M)) (t : Nat) (err : IcmpError M) :
    written (tr ++ [.icmp t err]) = written tr := by
  unfold written
  rw [sendStream_snoc_icmp]

private theorem sentNew_snoc_icmp {M : Type} (a : Agreed) (tr : List (Entry M)) (t : Nat)
    (err : IcmpError M) :
    sentNew a (tr ++ [.icmp t err]) = sentNew a tr := by
  unfold sentNew
  rw [prefixes_snoc, List.map_append, List.sum_append]
  simp

private theorem reducedThisWindow_snoc_icmp {M : Type} (a : Agreed) (tr : List (Entry M)) (t : Nat)
    (err : IcmpError M) :
    reducedThisWindow a (tr ++ [.icmp t err]) = reducedThisWindow a tr := by
  have hlast : lastReductionOffset a (tr ++ [.icmp t err]) = lastReductionOffset a tr := by
    unfold lastReductionOffset
    rw [prefixes_snoc, List.foldl_append]
    rfl
  unfold reducedThisWindow
  rw [hlast, proj_snoc_icmp, sentNew_snoc_icmp]

private theorem sentOnce_snoc_icmp {M : Type} (a : Agreed) (tr : List (Entry M)) (t : Nat)
    (err : IcmpError M) {i : Nat} (hi : i < tr.length) (s : Tx) :
    sentOnce a (tr ++ [.icmp t err]) i s ↔ sentOnce a tr i s := by
  unfold sentOnce
  constructor
  · intro h j hj hne z m hzj hss y hocc hout
    exact h j (by simp; omega) hne z m (by rwa [getElem?_snoc_lt hj])
      (by rwa [take_snoc_le tr _ (by omega)]) y hocc
      (fun l hl1 hl2 => by
        rw [take_snoc_le tr _ (by omega)]
        exact hout l hl1 hl2)
  · intro h j _ hne z m hzj hss y hocc hout
    have hjlt : j < tr.length := lt_of_getElem?_snoc_ne hzj (by intro h; cases h)
    rw [getElem?_snoc_lt hjlt] at hzj
    rw [take_snoc_le tr _ (by omega)] at hss
    exact h j hjlt hne z m hzj hss y hocc (fun l hl1 hl2 => by
      have := hout l hl1 hl2
      rwa [take_snoc_le tr _ (by omega)] at this)

private theorem rtoRecoveryPoint_snoc_icmp {M : Type} (a : Agreed) (tr : List (Entry M))
    (t : Nat) (err : IcmpError M) :
    rtoRecoveryPoint a (tr ++ [.icmp t err]) = rtoRecoveryPoint a tr := by
  unfold rtoRecoveryPoint; rw [prefixes_snoc, List.foldl_append]; rfl

private theorem stalledSince_snoc_icmp {M : Type} (a : Agreed) (tr : List (Entry M))
    (t : Nat) (err : IcmpError M) (y : UInt32)
    (hout : outstanding (sndState a (proj tr)) y = true) :
    stalledSince a (tr ++ [.icmp t err]) y = stalledSince a tr y := by
  unfold stalledSince
  rw [prefixes_snoc, List.foldl_append]
  dsimp only [List.foldl]
  rw [proj_snoc_icmp, hout]; rfl

private theorem probeTransmissions_snoc_icmp {M : Type} (a : Agreed) (tr : List (Entry M))
    (t : Nat) (err : IcmpError M) (y : UInt32)
    (hout : outstanding (sndState a (proj tr)) y = true) :
    probeTransmissions a (tr ++ [.icmp t err]) y = probeTransmissions a tr y := by
  unfold probeTransmissions
  rw [prefixes_snoc, List.foldl_append]
  dsimp only [List.foldl]
  rw [proj_snoc_icmp, hout]; rfl

private theorem lastSend_snoc_icmp {M : Type} (p : RtoProfile) (a : Agreed)
    (tr : List (Entry M)) (t : Nat) (err : IcmpError M) (y : UInt32) :
    lastSend p a (tr ++ [.icmp t err]) y = lastSend p a tr y := by
  unfold lastSend; rw [prefixes_snoc, List.foldl_append]; rfl

private theorem sameStall_snoc_icmp {M : Type} (a : Agreed) (tr : List (Entry M))
    (t : Nat) (err : IcmpError M) (y : UInt32) (k : Nat)
    (hs : sameStall a tr y k tr.length) :
    sameStall a (tr ++ [.icmp t err]) y k (tr ++ [Entry.icmp t err]).length := by
  have hlen : (tr ++ [Entry.icmp t err]).length = tr.length + 1 := by simp
  have hp_ge : ∀ l, tr.length ≤ l → proj ((tr ++ [Entry.icmp t err]).take l) = proj tr := by
    intro l hl
    by_cases h1 : l = tr.length
    · subst h1; rw [take_snoc_le _ _ (Nat.le_refl _), List.take_length]
    · have htk : (tr ++ [Entry.icmp t err]).take l = tr ++ [.icmp t err] :=
        List.take_of_length_le (by simp; omega)
      rw [htk, proj_snoc_icmp]
  have htake_full : proj ((tr ++ [Entry.icmp t err]).take (tr.length + 1)) = proj tr :=
    hp_ge (tr.length + 1) (by omega)
  have htake_old : proj (tr.take tr.length) = proj tr := by rw [List.take_length]
  rcases hs with ⟨hklt, h1, h2⟩
  rw [hlen]
  refine ⟨by omega, fun l hkl hlj => ?_, fun l rx m hkl hlj hget hack hact => ?_⟩
  · rw [htake_full]
    by_cases hlt : l ≤ tr.length
    · rw [take_snoc_le _ _ hlt]
      simpa [htake_old] using h1 l hkl hlt
    · rw [hp_ge l (by omega)]
      simpa [htake_old] using h1 tr.length (by omega) (Nat.le_refl _)
  · have hlt : l < tr.length := lt_of_getElem?_snoc_ne hget (by intro h; cases h)
    rw [getElem?_snoc_lt hlt] at hget
    rw [take_snoc_le _ _ (by omega), take_snoc_le _ _ (by omega)]
    exact h2 l rx m hkl hlt hget hack hact

private theorem rtoAfter_snoc_icmp {M : Type} (p : RtoProfile) (a : Agreed)
    (tr : List (Entry M)) (t : Nat) (err : IcmpError M) :
    rtoAfter p a (tr ++ [.icmp t err]) = rtoAfter p a tr := by
  unfold rtoAfter
  rw [prefixes_snoc, List.foldl_append]
  dsimp only [List.foldl, rtoStep]
  simp [proj_snoc_icmp]

private theorem urgentEndOffset_snoc_icmp {M : Type} (tr : List (Entry M))
    (t : Nat) (err : IcmpError M) :
    urgentEndOffset (tr ++ [.icmp t err]) = urgentEndOffset tr := by
  unfold urgentEndOffset; rw [prefixes_snoc, List.foldl_append]; rfl

private theorem sum_range_snoc {M : Type}
    (tr : List (Entry M)) (e1 : Entry M) (i : Nat) (hi : i < tr.length)
    (g1 g2 : Nat → Nat)
    (h1 : g1 tr.length = 0)
    (hagree : ∀ k, k < tr.length → g1 k = g2 k) :
    (((List.range (tr ++ [e1]).length).filter
        (fun k => i < k ∧ k ≤ (tr ++ [e1]).length - 1)).map g1).sum =
    (((List.range tr.length).filter (fun k => i < k ∧ k ≤ tr.length - 1)).map g2).sum := by
  have hlen : (tr ++ [e1]).length = tr.length + 1 := by simp
  rw [hlen, List.range_succ, List.filter_append, List.map_append, List.sum_append]
  have hc1 : decide (i < tr.length ∧ tr.length ≤ tr.length + 1 - 1) = true := by simp; omega
  have htail : (([tr.length].filter (fun k => decide (i < k ∧ k ≤ tr.length + 1 - 1))).map g1).sum = 0 := by
    simp only [List.filter_cons, hc1, ↓reduceIte, List.filter_nil, List.map_cons, List.map_nil,
      h1, List.sum_cons, List.sum_nil]
    rfl
  rw [htail, Nat.add_zero]
  have hfeq : (List.range tr.length).filter (fun k => decide (i < k ∧ k ≤ tr.length + 1 - 1)) =
      (List.range tr.length).filter (fun k => decide (i < k ∧ k ≤ tr.length - 1)) := by
    apply List.filter_congr; intro k hk
    have hklt := List.mem_range.mp hk
    simp only [decide_eq_decide]; omega
  rw [hfeq]
  congr 1
  apply List.map_congr_left; intro k hk
  exact hagree k (List.mem_range.mp (List.mem_filter.mp hk).1)

private theorem maxSmss_snoc_icmp {M : Type}
    (tr : List (Entry M)) (t : Nat) (err : IcmpError M)
    (i : Nat) (hi : i < tr.length) :
    let tr' := tr ++ [.icmp t err]
    maxSmssInRange tr' i (tr'.length - 1) = maxSmssInRange tr i (tr.length - 1) := by
  dsimp only
  have hlen : (tr ++ [Entry.icmp t err]).length = tr.length + 1 := by simp
  unfold maxSmssInRange
  rw [hlen, List.range_succ, List.filter_append, List.filterMap_append]
  have hc1 : decide (i < tr.length ∧ tr.length ≤ tr.length + 1 - 1) = true := by simp; omega
  simp only [List.filter_cons, hc1, ↓reduceIte, List.filter_nil, List.filterMap_cons,
    List.filterMap_nil, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
    List.getElem?_cons_zero, List.append_nil]
  have hfeq : (List.range tr.length).filter (fun k => decide (i < k ∧ k ≤ tr.length + 1 - 1)) =
      (List.range tr.length).filter (fun k => decide (i < k ∧ k ≤ tr.length - 1)) := by
    apply List.filter_congr; intro k hk
    have hklt := List.mem_range.mp hk
    simp only [decide_eq_decide]; omega
  rw [hfeq]
  congr 1
  apply List.filterMap_congr; intro k hk
  have hklt := List.mem_range.mp (List.mem_filter.mp hk).1
  rw [getElem?_snoc_lt hklt]

private theorem listenCarried_snoc_icmp_of_ne_start {M : Type} (a : Agreed) (xs : List (Ev M))
    (t : Nat) (err : IcmpError M)
    (hne : phase a (proj (entries xs)) ≠ .start) :
    listenCarried a (xs ++ [Ev.entry (Entry.icmp t err)]) = listenCarried a xs := by
  have hp1 : proj (entries (xs ++ [Ev.entry (Entry.icmp t err)])) = proj (entries xs) := by
    rw [entries_snoc_icmp, proj_snoc_icmp]
  have hsp : startPrefix a (xs ++ [Ev.entry (Entry.icmp t err)]) = startPrefix a xs := by
    unfold startPrefix
    have hlen : (xs ++ [Ev.entry (Entry.icmp t err)]).length + 1 = (xs.length + 1) + 1 := by simp
    rw [hlen, List.range_succ, List.filter_append]
    have hne_b : (phase a (proj (entries xs)) == .start) = false := beq_eq_false_iff_ne.mpr hne
    have hf1 : (phase a (proj (entries ((xs ++ [Ev.entry (Entry.icmp t err)]).take (xs.length + 1)))) == .start) = false := by
      rw [List.take_of_length_le (by simp), hp1, hne_b]
    have hfc : (List.range (xs.length + 1)).filter
        (fun n => phase a (proj (entries ((xs ++ [Ev.entry (Entry.icmp t err)]).take n))) == .start) =
        (List.range (xs.length + 1)).filter
        (fun n => phase a (proj (entries (xs.take n))) == .start) := by
      apply List.filter_congr; intro n hn
      have hle : n ≤ xs.length := Nat.lt_succ_iff.mp (List.mem_range.mp hn)
      rw [List.take_append_of_le_length hle]
    rw [hfc]
    simp only [List.filter_cons, hf1, Bool.false_eq_true, ↓reduceIte, List.filter_nil, List.append_nil]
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

private theorem incReopens_snoc_same_proto {Secret M : Type}
    {cfgOf : Secret → LocalConfig} {secret : Secret} {tolPpm : Nat}
    (init : List (Inc M)) (inc : Inc M) (e1 : Ev M)
    (hproto : ({ inc with own := inc.own ++ [e1] } : Inc M).proto = inc.proto)
    (h : IncReopens cfgOf secret tolPpm (init ++ [inc])) :
    IncReopens cfgOf secret tolPpm (init ++ [{ inc with own := inc.own ++ [e1] }]) := by
  let inc' : Inc M := { inc with own := inc.own ++ [e1] }
  have hres_eq : ∀ rest : List (Conn M),
      proj (entries (resumedOwn (rest ++ [inc'.toConn]))) =
      proj (entries (resumedOwn (rest ++ [inc.toConn]))) := by
    intro rest
    cases rest with
    | nil =>
      cases hs : inc.start with
      | resumed _ =>
        simp only [List.nil_append, resumedOwn, inc', Inc.toConn, hs, Start.isResumed, ↓reduceIte]
        have heq1 : proj (entries (inc.carried ++ (inc.own ++ [e1]))) =
            proj (entries (inc.carried ++ inc.own)) := hproto
        have hcar : proj (entries (inc.carried ++ (inc.own ++ [e1]))) =
            proj (entries inc.carried) ++ proj (entries (inc.own ++ [e1])) := by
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

private theorem smssCap_snoc_icmp {M : Type} (cfg : LocalConfig) (net : Network) (a : Agreed)
    (tr : List (Entry M)) (t : Nat) (err : IcmpError M) :
    smssCap cfg net a (tr ++ [.icmp t err]) = smssCap cfg net a tr := by
  have route : routeOptionFloor net (tr ++ [.icmp t err]) = routeOptionFloor net tr := by
    simp [routeOptionFloor, userRoute, returnRoutes, lastCall_append, lastCall, List.filterMap_append]
  unfold smssCap
  rw [proj_snoc_icmp, route]

/-- The native reading is `Quench` only for an IPv4 Source Quench (ICMP type 4). -/
private theorem icmp_reading_quench (msg : fictionet_interface_datagrams.IcmpMessage) (v6 : Bool)
    (reading : icmp.reading msg v6 = ok .Quench) :
    v6 = false ∧ msg.kind.val = 4 := by
  cases v6 with
  | false =>
    refine ⟨rfl, ?_⟩
    by_contra hk
    have hk' : msg.kind ≠ 4#u8 := fun h => hk (by rw [h]; rfl)
    unfold icmp.reading at reading
    simp only [Bool.false_eq_true, ↓reduceIte, hk'] at reading
    split at reading
    · split at reading
      · iterate 6
          obtain ⟨_, _, reading⟩ := TcpLayerArrive.bind_ok_inv reading
        cases TcpLayerArrive.ok_inj reading
      · split at reading <;> cases TcpLayerArrive.ok_inj reading
    · cases TcpLayerArrive.ok_inj reading
  | true =>
    exfalso
    unfold icmp.reading at reading
    simp only [↓reduceIte] at reading
    split at reading
    · iterate 14
        obtain ⟨_, _, reading⟩ := TcpLayerArrive.bind_ok_inv reading
      cases TcpLayerArrive.ok_inj reading
    · split at reading
      · split at reading <;> cases TcpLayerArrive.ok_inj reading
      · cases TcpLayerArrive.ok_inj reading

/-- Appending only the matched `.icmp t err` entry (a quote this end ignores, or an
in-flight error it keeps without a report) preserves `EndpointTraceUntimed` and
`NoPendingEndpointObligations`, given the RFC 1191 reaction rule for this entry
and that a soft in-flight error owes no report (reports off). -/
private theorem endpointTraceUntimed_and_noPending_snoc_icmp_quiet
    {Secret M : Type} (cfgOf : Secret → LocalConfig) (secret : Secret)
    (net : Network) (tolPpm : Nat) (cfg : EndpointConfig) (a : Agreed)
    (tr : List (Entry M)) (reopened : Bool) (t : Nat) (err : IcmpError M)
    (htr : EndpointTraceUntimed cfgOf secret net tolPpm cfg a tr reopened)
    (hno : NoPendingEndpointObligations cfg a tr reopened)
    (ht : ∀ e ∈ tr, e.time ≤ t)
    (hquiet : err.soft = true → err.seqInFlight a (proj tr) = true → reportsOn cfg tr = false)
    (pmtu : IcmpPathMtuOk (cfgOf secret) a (tr ++ [Entry.icmp t err])) :
    EndpointTraceUntimed cfgOf secret net tolPpm cfg a (tr ++ [Entry.icmp t err]) reopened ∧
    NoPendingEndpointObligations cfg a (tr ++ [Entry.icmp t err]) reopened := by
  let e : Entry M := .icmp t err
  let tr' : List (Entry M) := tr ++ [e]
  have hproj' : proj tr' = proj tr := proj_snoc_icmp tr t err
  rcases htr with
    ⟨hShape, hTimes, hCfgV, hTsEq, hValidU,
     hRttClear, hRetxTim, hTimResend, hRttSamp, hRttPerRtt,
     hR1, hR2, hTimClose, hKeepAlive, hCongRec,
     hCaPerRtt, hCwndBnd, hEceTim, hEcnResp, hCwndRed,
     hCloseRep, hUrgRep, hSendUrg, hWinUpd, hUserState,
     hOpen, hPush, hIcmp, hIpFields, hLossRec,
     hLocAddr, hRetRoute, hSendData, hSendAfter, hFinAfter,
     hAbortCall, hRecvData, hAbortClose, hRefused, hCloseCall,
     hLossDet, hSynReq, hUserTim, hRepSound, hTsOffer, hChallenge, hIsn⟩
  rcases hno with
    ⟨hNoReset, hNoClosed, hNoUrg, hNoIcmp, hNoClose, hNoR2,
     hNoLoss1, hNoRepairs, hNoLoss2, hNoRtt, hNoUtExp, hNoUtClose⟩
  constructor
  · refine ⟨?_, ?_, hCfgV, hTsEq, by rw [hproj']; exact hValidU,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    -- ShapeOk
    · intro x hx
      rw [List.mem_append, List.mem_singleton] at hx
      rcases hx with h | rfl
      · exact hShape x h
      · trivial
    -- EntryTimesOk
    · intro i j hij x y hx hy
      have hjlt : j < tr.length + 1 := by
        have := (List.getElem?_eq_some_iff.mp hy).1; simpa [tr'] using this
      by_cases hjeq : j = tr.length
      · subst hjeq
        have hy' : y = e := Option.some.inj (by simpa [tr'] using hy.symm)
        subst hy'
        rw [getElem?_snoc_lt (by omega)] at hx
        exact ht x (List.mem_of_getElem? hx)
      · have hj' : j < tr.length := by omega
        rw [getElem?_snoc_lt (by omega)] at hx
        rw [getElem?_snoc_lt hj'] at hy
        exact hTimes i j hij x y hx hy
    -- RttClearOk
    · exact icmpForallPrefixesSnoc hRttClear trivial
    -- RetransmitTimingOk
    · exact icmpForallPrefixesSnoc hRetxTim trivial
    -- TimeoutResendOk
    · intro i j t0 hij hi hne
      dsimp only
      intro x m hj hsack hmid hlt hdata hretx z hz
      have hjlt := lt_of_getElem?_snoc_ne hj (by simp [e])
      have hilt : i < tr.length := by omega
      rw [getElem?_snoc_lt hilt] at hi
      rw [getElem?_snoc_lt hjlt] at hj
      rw [take_snoc_le tr e (by omega)] at hne hsack
      rw [take_snoc_le tr e (by omega), take_snoc_le tr e (by omega)] at hlt
      rw [take_snoc_le tr e (by omega)] at hretx hz
      have hmid' : ∀ k, i < k → k < j → ∀ r m', tr[k]? = some (.received r m') →
          r.d.action = .process → r.seg.sackValues = [] := fun k hik hkj r m' hk =>
        hmid k hik hkj r m' (by rwa [getElem?_snoc_lt (by omega)])
      obtain ⟨k, y, n, hik, hkj, hk, hss, hocc⟩ :=
        hTimResend i j t0 hij hi hne x m hj hsack hmid' hlt hdata hretx z hz
      exact ⟨k, y, n, hik, hkj, by rwa [getElem?_snoc_lt (by omega)],
        by rwa [take_snoc_le tr e (by omega)], hocc⟩
    -- RttSamplesOk
    · intro k tk r hk
      have hklt := lt_of_getElem?_snoc_ne hk (by simp [e])
      rw [getElem?_snoc_lt hklt] at hk
      obtain ⟨j, x, m, hjk, htrig, hnrtt, hacks, hdisj⟩ := hRttSamp k tk r hk
      refine ⟨j, x, m, hjk, by rwa [take_snoc_le tr e (by omega)],
        by rwa [take_snoc_le tr e (by omega)],
        by rwa [take_snoc_le tr e (by omega)], ?_⟩
      rcases hdisj with ⟨i, s, n, hij, hi, hss, hout, hr, honce⟩ | ⟨hts, hticks⟩
      · refine Or.inl ⟨i, s, n, hij, by rwa [getElem?_snoc_lt (by omega)],
          by rwa [take_snoc_le tr e (by omega)],
          by rwa [take_snoc_le tr e (by omega)], hr, ?_⟩
        rwa [take_snoc_le tr e (by omega)]
      · exact Or.inr ⟨by rwa [take_snoc_le tr e (by omega)], hticks⟩
    -- RttPerRttOk
    · intro i j s n x m hij _ hi hj hss honce hout hsampling
      have hjlt := lt_of_getElem?_snoc_ne hj (by simp [e])
      have hilt : i < tr.length := by omega
      rw [getElem?_snoc_lt hilt] at hi
      rw [getElem?_snoc_lt hjlt] at hj
      rw [take_snoc_le tr e (by omega)] at hss
      rw [take_snoc_le tr e (by omega)] at honce
      rw [take_snoc_le tr e (by omega), take_snoc_le tr e (by omega)] at hout
      have hsamp := (rttSamplingPossible_append a tr [e] i j hjlt).mp hsampling
      obtain ⟨k, hik, hkre, tk, r, hk⟩ := hNoRtt i j s n x m hij hi hj hss honce hout hsamp
      have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
      exact ⟨k, hik, by rwa [reactionEnd_snoc_icmp tr t err hjlt], tk, r, by rwa [getElem?_snoc_lt hklt]⟩
    -- R1Ok
    · exact r1Ok_snoc_nonSend cfg a tr e (by intro x m; simp [e]) hR1
    -- R2Ok
    · refine ⟨fun j z n hj hss y hocc hout r2 hr2 => ?_, fun i ti hi _ y heo r2 hr2 hreach hpa => ?_⟩
      · have hjlt := lt_of_getElem?_snoc_ne hj (by simp [e])
        rw [getElem?_snoc_lt hjlt] at hj
        rw [take_snoc_le tr e (by omega)] at hss hout hr2 ⊢
        exact hR2.1 j z n hj hss y hocc hout r2 hr2
      · have hilt := lt_of_getElem?_snoc_ne hi (by simp [e])
        rw [getElem?_snoc_lt hilt] at hi
        rw [take_snoc_le tr e (by omega)] at heo hr2 hreach hpa
        have hi1 : i + 1 < tr.length := hNoR2 i ti hi y heo r2 hr2 hreach hpa
        obtain ⟨k, tk, hir, hk⟩ := hR2.2 i ti hi hi1 y heo r2 hr2 hreach hpa
        rcases hk with hk | ⟨hph, hpo, hk⟩
        · have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
          exact ⟨k, tk, by rwa [inResponse_snoc_le tr e (by omega)], Or.inl (by rwa [getElem?_snoc_lt hklt])⟩
        · have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
          exact ⟨k, tk, by rwa [inResponse_snoc_le tr e (by omega)],
            Or.inr ⟨by rwa [take_snoc_le tr e (by omega)], by rwa [take_snoc_le tr e (by omega)],
              by rwa [getElem?_snoc_lt hklt]⟩⟩
    -- TimeoutCloseOk
    · intro i ti c hc hi
      have hilt := lt_of_getElem?_snoc_ne hi (by simp [e])
      rw [getElem?_snoc_lt hilt] at hi
      rw [take_snoc_le tr e (by omega)]
      rcases hTimClose i ti c hc hi with
        ⟨j, te, y, r2, hir, hj, hpa, heo, hr2, hreach, hsyn⟩ | h2 | h3
      · have hjlt : j < i := lt_of_inResponse hir
        left
        refine ⟨j, te, y, r2, by rwa [inResponse_snoc_le tr e (by omega)],
          by rwa [getElem?_snoc_lt (by omega)], ?_⟩
        rw [take_snoc_le tr e (by omega)]
        exact ⟨hpa, heo, hr2, hreach, hsyn⟩
      · exact Or.inr (Or.inl h2)
      · exact Or.inr (Or.inr h3)
    -- KeepAliveOk
    · exact icmpForallPrefixesSnoc hKeepAlive trivial
    -- CongestionRecordsOk
    · exact hCongRec.snoc_nonSend_nonRecord (fun _ _ h => nomatch h) (fun _ _ h => nomatch h)
    -- CaPerRttOk
    · intro i j s n x m hij hi hj hss hout
      have hjlt := lt_of_getElem?_snoc_ne hj (by simp [e])
      have hilt : i < tr.length := by omega
      rw [getElem?_snoc_lt hilt] at hi
      rw [getElem?_snoc_lt hjlt] at hj
      rw [take_snoc_le tr e (by omega)] at hss
      rw [take_snoc_le tr e (by omega), take_snoc_le tr e (by omega)] at hout
      have hre_eq := reactionEnd_snoc_icmp tr t err hjlt
      have hre_le := reactionEnd_le_length tr hjlt
      have hhi_lt : reactionEnd tr j - 1 < tr.length := by
        have : j + 1 ≤ reactionEnd tr j := by unfold reactionEnd; dsimp only; omega
        omega
      dsimp only
      rw [hre_eq, maxSmssInRange_snoc_icmp tr t err hhi_lt]
      simp only [tr', List.length_append, List.length_singleton]
      rw [icmpRangeFilterSnoc (by simp; omega)]
      refine le_trans (le_of_eq (congrArg List.sum ?_)) (hCaPerRtt i j s n x m hij hi hj hss hout)
      apply List.map_congr_left
      intro k hk
      have hklt : k < tr.length := List.mem_range.mp (List.mem_filter.mp hk).1
      rw [getElem?_snoc_lt hklt, take_snoc_le tr (Entry.icmp t err) (by omega)]
    -- CwndBoundOk
    · exact icmpForallPrefixesSnoc hCwndBnd trivial
    -- EceTimerOk
    · refine ⟨fun i x m hi hact hece hmay hred cv hcv hcwnd j s n hij hj hnew => ?_,
        fun i x m hi hact hece hmay hred cv hcv hcwnd k tk hik hk hmid => ?_⟩
      · have hjlt := lt_of_getElem?_snoc_ne hj (by simp [e])
        have hilt : i < tr.length := by omega
        rw [getElem?_snoc_lt hilt] at hi
        rw [getElem?_snoc_lt hjlt] at hj
        rw [take_snoc_le tr e (by omega)] at hmay hred hcv
        rw [take_snoc_le tr e (by omega)] at hnew
        obtain ⟨k, tk, hik, hkj, hk, hle⟩ :=
          hEceTim.1 i x m hi hact hece hmay hred cv hcv hcwnd j s n hij hj hnew
        exact ⟨k, tk, hik, hkj, by rwa [getElem?_snoc_lt (by omega)],
          by rwa [rtoAtReaction_snoc_icmp cfg.rto a tr t err hilt]⟩
      · have hklt := ecnHoldExpiry_snoc_lt hk (by simp [e, Entry.ecnHoldExpiry?])
        have hilt : i < tr.length := by omega
        rw [getElem?_snoc_lt hilt] at hi
        rw [getElem?_snoc_lt hklt] at hk
        rw [take_snoc_le tr e (by omega)] at hmay hred hcv
        have hmid' : ∀ j, i < j → j < k → ∀ e', tr[j]? = some e' →
            (e'.ecnHoldExpiry? = none) :=
          fun j hij hjk e' hj => hmid j hij hjk e' (by rwa [getElem?_snoc_lt (by omega)])
        rw [rtoAtReaction_snoc_icmp cfg.rto a tr t err hilt]
        exact hEceTim.2 i x m hi hact hece hmay hred cv hcv hcwnd k tk hik hk hmid'
    -- EcnResponseOk
    · intro i x m pc hi hact hece hest hmay hcv hred j s n hij hj hss hdata
      have hjlt := lt_of_getElem?_snoc_ne hj (by simp [e])
      have hilt : i < tr.length := by omega
      rw [getElem?_snoc_lt hilt] at hi
      rw [getElem?_snoc_lt hjlt] at hj
      rw [take_snoc_le tr e (by omega)] at hest hmay hcv hred
      rw [take_snoc_le tr e (by omega)] at hss
      obtain ⟨k, tk, cv, hik, hkj, hk, h1, h2⟩ :=
        hEcnResp i x m pc hi hact hece hest hmay hcv hred j s n hij hj hss hdata
      exact ⟨k, tk, cv, hik, hkj, by rwa [getElem?_snoc_lt (by omega)],
        by rwa [take_snoc_le tr e (by omega)], by rwa [take_snoc_le tr e (by omega)]⟩
    -- CwndReducedOk
    · refine ⟨fun i ti cv pc hi hcv hlt hrec hect j x m hij hj hnsyn hnd hnp => ?_,
        fun i ti hi hest hect j x m hij hj hnsyn hnd hnp => ?_,
        fun i x m pc hi hact hece hest hmay hect hcv hcwnd hred j s n hij hj hnsyn hnd hnp => ?_,
        fun i ti hi => ?_⟩
      · have hjlt := lt_of_getElem?_snoc_ne hj (by simp [e])
        have hilt : i < tr.length := by omega
        rw [getElem?_snoc_lt hilt] at hi; rw [getElem?_snoc_lt hjlt] at hj
        rw [take_snoc_le tr e (by omega)] at hcv hrec hect
        rw [take_snoc_le tr e (by omega)] at hnd hnp
        obtain ⟨k, tk, hik, hkj, hk⟩ := hCwndRed.1 i ti cv pc hi hcv hlt hrec hect j x m hij hj hnsyn hnd hnp
        exact ⟨k, tk, hik, hkj, by rwa [getElem?_snoc_lt (by omega)]⟩
      · have hjlt := lt_of_getElem?_snoc_ne hj (by simp [e])
        have hilt : i < tr.length := by omega
        rw [getElem?_snoc_lt hilt] at hi; rw [getElem?_snoc_lt hjlt] at hj
        rw [take_snoc_le tr e (by omega)] at hest hect
        rw [take_snoc_le tr e (by omega)] at hnd hnp
        obtain ⟨k, tk, hik, hkj, hk⟩ := hCwndRed.2.1 i ti hi hest hect j x m hij hj hnsyn hnd hnp
        exact ⟨k, tk, hik, hkj, by rwa [getElem?_snoc_lt (by omega)]⟩
      · have hjlt := lt_of_getElem?_snoc_ne hj (by simp [e])
        have hilt : i < tr.length := by omega
        rw [getElem?_snoc_lt hilt] at hi; rw [getElem?_snoc_lt hjlt] at hj
        rw [take_snoc_le tr e (by omega)] at hest hmay hect hcv hred
        rw [take_snoc_le tr e (by omega)] at hnd hnp
        obtain ⟨k, tk, hik, hkj, hk⟩ :=
          hCwndRed.2.2.1 i x m pc hi hact hece hest hmay hect hcv hcwnd hred j s n hij hj hnsyn hnd hnp
        exact ⟨k, tk, hik, hkj, by rwa [getElem?_snoc_lt (by omega)]⟩
      · have hilt := lt_of_getElem?_snoc_ne hi (by simp [e])
        rw [getElem?_snoc_lt hilt] at hi
        obtain ⟨j, hji, hmid, hdisj⟩ := hCwndRed.2.2.2 i ti hi
        refine ⟨j, hji, fun k hjk hki tk => by rw [getElem?_snoc_lt (by omega)]; exact hmid k hjk hki tk, ?_⟩
        rcases hdisj with ⟨t', cv, pc, hj, hcv, hlt, hrec⟩ | ⟨t', hj⟩ | ⟨t', y, hj⟩ | ⟨x, m, hj, h1, h2, h3, h4⟩
        · exact Or.inl ⟨t', cv, pc, by rwa [getElem?_snoc_lt (by omega)],
            by rwa [take_snoc_le tr e (by omega)], hlt, by rwa [take_snoc_le tr e (by omega)]⟩
        · exact Or.inr (Or.inl ⟨t', by rwa [getElem?_snoc_lt (by omega)]⟩)
        · exact Or.inr (Or.inr (Or.inl ⟨t', y, by rwa [getElem?_snoc_lt (by omega)]⟩))
        · exact Or.inr (Or.inr (Or.inr ⟨x, m, by rwa [getElem?_snoc_lt (by omega)], h1, h2,
            by rwa [take_snoc_le tr e (by omega)], by rwa [take_snoc_le tr e (by omega)]⟩))
    -- CloseReportOk
    · intro i _
      refine ⟨fun x m hi hact => ?_, fun ti cl hi hfin => ?_⟩
      · have hilt := lt_of_getElem?_snoc_ne hi (by simp [e])
        rw [getElem?_snoc_lt hilt] at hi
        have hi1 : i + 1 < tr.length := hNoReset i x m hi hact
        obtain ⟨k, tk, hir, hk⟩ := (hCloseRep i hi1).1 x m hi hact
        have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
        exact ⟨k, tk, by rwa [inResponse_snoc_le tr e (by omega)],
          by rw [getElem?_snoc_lt hklt, take_snoc_le tr e (by omega)]; exact hk⟩
      · have hilt := lt_of_getElem?_snoc_ne hi (by simp [e])
        rw [getElem?_snoc_lt hilt] at hi
        have hi1 : i + 1 < tr.length := hNoClosed i ti cl hi hfin
        obtain ⟨k, tk, hir, hk⟩ := (hCloseRep i hi1).2 ti cl hi hfin
        have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
        exact ⟨k, tk, by rwa [inResponse_snoc_le tr e (by omega)], by rwa [getElem?_snoc_lt hklt]⟩
    -- UrgentReportOk
    · intro i x m hi _ hact
      dsimp only
      intro hest hfin uOff huo hcu hup
      have hilt := lt_of_getElem?_snoc_ne hi (by simp [e])
      rw [getElem?_snoc_lt hilt] at hi
      rw [take_snoc_le tr e (by omega)] at hest hfin huo hcu hup ⊢
      obtain ⟨k, tk, n, hik, hkre, hk, hn⟩ := hNoUrg i x m hi hact hest hfin uOff huo hcu hup
      have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
      exact ⟨k, tk, n, hik, by rwa [reactionEnd_snoc_icmp tr t err hilt],
        by rwa [getElem?_snoc_lt hklt], hn⟩
    -- SendUrgentOk
    · exact icmpForallPrefixesSnoc hSendUrg trivial
    -- WindowUpdateBackedOk
    · intro i x m hi
      dsimp only
      intro hba hwu hall j tj n hji hj hack hnsyn hnrst hmid
      have hilt := lt_of_getElem?_snoc_ne hi (by simp [e])
      have hjlt : j < tr.length := by omega
      rw [getElem?_snoc_lt hilt] at hi; rw [getElem?_snoc_lt hjlt] at hj
      rw [take_snoc_le tr e (by omega)] at hba hwu hall ⊢
      rw [take_snoc_le tr e (by omega)]
      have hmid' : ∀ k, j < k → k < i → ∀ y o, tr[k]? = some (.sent y o) →
          !(y.seg.header.flags.ack && !y.seg.header.flags.syn && !y.seg.header.flags.rst) :=
        fun k hjk hki y o hk => hmid k hjk hki y o (by rwa [getElem?_snoc_lt (by omega)])
      exact hWinUpd i x m hi hba hwu hall j tj n hji hj hack hnsyn hnrst hmid'
    -- UserCallsStateOk
    · exact icmpForallPrefixesSnoc hUserState trivial
    -- OpenOk
    · refine ⟨fun i ti ci hi => ?_, fun i ti ci er hi l b r hci hbad j x m hij hj hsyn => ?_⟩
      · have hilt := lt_of_getElem?_snoc_ne hi (by simp [e])
        rw [getElem?_snoc_lt hilt] at hi
        obtain ⟨h1, h2, h3⟩ := hOpen.1 i ti ci hi
        refine ⟨(fun l hl => ?_), (fun b r hci hb hval j x m hij hj hsyn hmid => ?_), h3⟩
        · obtain ⟨hla, hs, hr⟩ := h1 l hl
          refine ⟨hla, fun x m hx => ?_, fun x m hx => ?_⟩
          · rw [List.mem_append, List.mem_singleton] at hx
            rcases hx with h | h
            · exact hs x m h
            · cases h
          · rw [List.mem_append, List.mem_singleton] at hx
            rcases hx with h | h
            · exact hr x m h
            · cases h
        · have hjlt := lt_of_getElem?_snoc_ne hj (by simp [e])
          rw [getElem?_snoc_lt hjlt] at hj
          have hmid' : ∀ k, i < k → k < j → ∀ y n, tr[k]? = some (.sent y n) →
              y.seg.header.flags.syn = false :=
            fun k hik hkj y n hk => hmid k hik hkj y n (by rwa [getElem?_snoc_lt (by omega)])
          obtain ⟨k, sk, addr, hik, hkj, hk, haddr⟩ := h2 b r hci hb hval j x m hij hj hsyn hmid'
          exact ⟨k, sk, addr, hik, hkj, by rwa [getElem?_snoc_lt (by omega)],
            fun n hjn => haddr n (by rwa [getElem?_snoc_lt hjlt] at hjn)⟩
      · have hjlt := lt_of_getElem?_snoc_ne hj (by simp [e])
        have hilt : i < tr.length := by omega
        rw [getElem?_snoc_lt hilt] at hi; rw [getElem?_snoc_lt hjlt] at hj
        obtain ⟨k, tk, l', b', r', hkj, hk⟩ := hOpen.2 i ti ci er hi l b r hci hbad j x m hij hj hsyn
        exact ⟨k, tk, l', b', r', hkj, by rwa [getElem?_snoc_lt (by omega)]⟩
    -- PushOk
    · intro hnf; exact icmpForallPrefixesSnoc (hPush hnf) trivial
    -- IcmpOk
    · obtain ⟨hIcmp, _⟩ := hIcmp
      refine ⟨?_, pmtu⟩
      refine ⟨fun i ti ci hi => ?_, fun i ti ie hi hlen => ?_⟩
      · have hilt := lt_of_getElem?_snoc_ne hi (by simp [e])
        rw [getElem?_snoc_lt hilt] at hi
        exact hIcmp.1 i ti ci hi
      · have hilt : i < tr.length := by simp only [List.length_append, List.length_singleton] at hlen; omega
        rw [getElem?_snoc_lt hilt] at hi
        refine ⟨fun hsoft hinf hron => ?_, fun hsoft k hik hrep => ?_⟩
        · rw [take_snoc_le tr e (by omega)] at hinf hron
          have hi1 : i + 1 < tr.length := hNoIcmp i ti ie hi hsoft hinf hron
          obtain ⟨t', ht'⟩ := (hIcmp.2 i ti ie hi hi1).1 hsoft hinf hron
          exact ⟨t', by rwa [getElem?_snoc_lt hi1]⟩
        · refine ⟨fun x m hk hrst => ?_, fun tk hk => ?_⟩
          · have hklt := lt_of_getElem?_snoc_ne hk (by simp [e])
            have hi1 : i + 1 < tr.length := by omega
            rw [getElem?_snoc_lt hklt] at hk
            rw [take_snoc_le tr e (by omega)]
            have hrep' : ∀ j, i < j → j < k → ∃ t' r, tr[j]? = some (.report t' r) :=
              fun j hij hjk => by
                obtain ⟨t', r, hj⟩ := hrep j hij hjk
                exact ⟨t', r, by rwa [getElem?_snoc_lt (by omega)] at hj⟩
            exact ((hIcmp.2 i ti ie hi hi1).2 hsoft k hik hrep').1 x m hk hrst
          · have hklt := lt_of_getElem?_snoc_ne hk (by simp [e])
            have hi1 : i + 1 < tr.length := by omega
            rw [getElem?_snoc_lt hklt] at hk
            have hrep' : ∀ j, i < j → j < k → ∃ t' r, tr[j]? = some (.report t' r) :=
              fun j hij hjk => by
                obtain ⟨t', r, hj⟩ := hrep j hij hjk
                exact ⟨t', r, by rwa [getElem?_snoc_lt (by omega)] at hj⟩
            exact ((hIcmp.2 i ti ie hi hi1).2 hsoft k hik hrep').2 tk hk
    -- IpFieldsOk
    · exact icmpForallPrefixesSnoc hIpFields trivial
    -- LossRecoveryOk
    · refine ⟨fun i ti y hi _ hep => ?_, ?_,
        fun i x m hi hrep _ => ?_, fun i x m hi hrep k tk cv hrek hk hcub hmid pc hpc => ?_,
        fun i j s n x m hi hrep i' hii' hi'j hi' hss x' m' hj hout hmid => ?_,
        fun i ti y hi _ => ?_, fun i s n ep r hi hss hep hr => ?_⟩
      · have hilt := lt_of_getElem?_snoc_ne hi (by simp [e])
        rw [getElem?_snoc_lt hilt] at hi
        rw [take_snoc_le tr e (by omega)] at hep ⊢
        obtain ⟨k, tk, cv, hik, hkre, hk, hle⟩ := hNoLoss1 i ti y hi hep
        have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
        exact ⟨k, tk, cv, hik, by rwa [reactionEnd_snoc_icmp tr t err hilt],
          by rwa [getElem?_snoc_lt hklt], hle⟩
      · exact recoveryRoundOk_snoc_nonSend hLossRec.2.1 (fun s n => by simp [e])
      · have hilt := lt_of_getElem?_snoc_ne hi (by simp [e])
        rw [getElem?_snoc_lt hilt] at hi
        rw [take_snoc_le tr e (by omega)] at hrep
        obtain ⟨k, tk, cv, hik, hkre, hk, hle⟩ := hNoRepairs i x m hi hrep
        have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
        exact ⟨k, tk, cv, hik, by rwa [reactionEnd_snoc_icmp tr t err hilt],
          by rwa [getElem?_snoc_lt hklt], hle⟩
      · have hilt := lt_of_getElem?_snoc_ne hi (by simp [e])
        have hklt := lt_of_getElem?_snoc_ne hk (by simp [e])
        rw [getElem?_snoc_lt hilt] at hi; rw [getElem?_snoc_lt hklt] at hk
        rw [take_snoc_le tr e (by omega)] at hrep
        rw [take_snoc_le tr e (by omega)] at hcub hpc
        rw [reactionEnd_snoc_icmp tr t err hilt] at hrek
        have hmid' : ∀ j, i < j → j < k → ∀ e', tr[j]? = some e' →
            (match e' with
             | .lossDetected _ _ | .timerExpired _ | .idleRestart _ _ => False
             | .congestion _ c' =>
                 reactionEnd tr i ≤ j →
                 ∀ pc', congestionNow (tr.take j) = some pc' → pc'.cwnd ≤ c'.cwnd
             | _ => True) := by
          intro j hij hjk e' hj
          have hm := hmid j hij hjk e' (by rwa [getElem?_snoc_lt (by omega)])
          cases e' with
          | congestion _ c' =>
            intro hrej pc' hpc'
            exact hm (by rwa [reactionEnd_snoc_icmp tr t err hilt]) pc' (by rwa [take_snoc_le tr e (by omega)])
          | _ => exact hm
        exact hLossRec.2.2.2.1 i x m hi hrep k tk cv hrek hk hcub hmid' pc hpc
      · have hjlt := lt_of_getElem?_snoc_ne hj (by simp [e])
        have hilt := lt_of_getElem?_snoc_ne hi (by simp [e])
        have hi'lt : i' < tr.length := by omega
        rw [getElem?_snoc_lt hilt] at hi; rw [getElem?_snoc_lt hi'lt] at hi'; rw [getElem?_snoc_lt hjlt] at hj
        rw [take_snoc_le tr e (by omega)] at hrep
        rw [take_snoc_le tr e (by omega)] at hss
        rw [take_snoc_le tr e (by omega), take_snoc_le tr e (by omega)] at hout
        have hre_eq := reactionEnd_snoc_icmp tr t err hjlt
        have hre_le := reactionEnd_le_length tr hjlt
        have hhi_lt : reactionEnd tr j - 1 < tr.length := by
          have : j + 1 ≤ reactionEnd tr j := by unfold reactionEnd; dsimp only; omega
          omega
        rw [hre_eq] at hmid ⊢
        rw [maxSmssInRange_snoc_icmp tr t err hhi_lt]
        simp only [tr', List.length_append, List.length_singleton]
        rw [icmpRangeFilterSnoc (by simp; omega)]
        have hmid' : ∀ k, i < k → k ≤ reactionEnd tr j - 1 → ∀ e', tr[k]? = some e' →
            (match e' with
             | .lossDetected _ _ | .timerExpired _ | .idleRestart _ _ => False
             | .congestion _ c' =>
                 reactionEnd tr i ≤ k →
                 ∀ pc', congestionNow (tr.take k) = some pc' → pc'.cwnd ≤ c'.cwnd
             | _ => True) := by
          intro k hik hkh e' hk
          have hm := hmid k hik hkh e' (by rwa [getElem?_snoc_lt (by omega)])
          cases e' with
          | congestion _ c' =>
            intro hrek pc' hpc'
            exact hm (by rwa [reactionEnd_snoc_icmp tr t err hilt]) pc' (by rwa [take_snoc_le tr e (by omega)])
          | _ => exact hm
        refine le_trans (le_of_eq (congrArg List.sum ?_))
          (hLossRec.2.2.2.2.1 i j s n x m hi hrep i' hii' hi'j hi' hss x' m' hj hout hmid')
        apply List.map_congr_left
        intro k hk
        have hklt : k < tr.length := List.mem_range.mp (List.mem_filter.mp hk).1
        rw [getElem?_snoc_lt hklt, take_snoc_le tr (Entry.icmp t err) (by omega)]
      · dsimp only
        intro hdisj
        have hilt := lt_of_getElem?_snoc_ne hi (by simp [e])
        rw [getElem?_snoc_lt hilt] at hi
        rw [take_snoc_le tr e (by omega)] at hdisj ⊢
        obtain ⟨k, tk, cv, pc, hik, hkre, hk, hpc, h1, h2, h3, h4⟩ := hNoLoss2 i ti y hi hdisj
        have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
        exact ⟨k, tk, cv, pc, hik, by rwa [reactionEnd_snoc_icmp tr t err hilt],
          by rwa [getElem?_snoc_lt hklt], hpc, h1, h2, h3, h4⟩
      · have hilt := lt_of_getElem?_snoc_ne hi (by simp [e])
        rw [getElem?_snoc_lt hilt] at hi
        rw [take_snoc_le tr e (by omega)] at hss hep hr
        simp only [tr', List.length_append, List.length_singleton]
        rw [icmpRangeFilterSnoc (by simp [e])]
        refine le_trans (le_of_eq (congrArg List.length ?_))
          (hLossRec.2.2.2.2.2.2 i s n ep r hi hss hep hr)
        apply List.filter_congr
        intro k hk
        have hklt : k < tr.length := List.mem_range.mp hk
        rw [getElem?_snoc_lt hklt, take_snoc_le tr (Entry.icmp t err) (by omega)]
    -- LocalAddressOk
    · intro i j x m hij hj
      have hjlt := lt_of_getElem?_snoc_ne hj (by simp [e])
      have hilt : i < tr.length := by omega
      rw [getElem?_snoc_lt hjlt] at hj
      obtain ⟨h1, h2⟩ := hLocAddr i j x m hij hj
      exact ⟨fun y n hi => h1 y n (by rwa [getElem?_snoc_lt hilt] at hi),
        fun y n hi => h2 y n (by rwa [getElem?_snoc_lt hilt] at hi)⟩
    -- ReturnRouteFromOptionOk
    · intro x m hx
      rw [List.mem_append, List.mem_singleton] at hx
      rcases hx with h | h
      · exact hRetRoute x m h
      · cases h
    -- SendDataOk, SendAfterCloseOk, FinAfterCloseOk, AbortCallOk, ReceiveDataOk
    · exact icmpForallPrefixesSnoc hSendData trivial
    · exact icmpForallPrefixesSnoc hSendAfter trivial
    · exact icmpForallPrefixesSnoc hFinAfter trivial
    · intro pe hpe hnf
      rw [prefixes_snoc, List.mem_append, List.mem_singleton] at hpe
      rcases hpe with h | rfl
      · exact hAbortCall pe h hnf
      · trivial
    · exact icmpForallPrefixesSnoc hRecvData trivial
    -- AbortCloseOk
    · intro i ti hi
      have hilt := lt_of_getElem?_snoc_ne hi (by simp [e])
      rw [getElem?_snoc_lt hilt] at hi
      rcases hAbortClose i ti hi with
        ⟨j, hji, tj, hj⟩ | ⟨j, hji, tj, bs, er, hj, hrec, ht1, hr1⟩ |
        ⟨j, hji, tj, ie, hj, hhard, hinf⟩ | ⟨j, hji, tj, hj, hrcvd⟩ | ⟨j, hji, tj, hj⟩ | ⟨j, hji, xr, mr, hj, hab⟩
      · exact Or.inl ⟨j, hji, tj, by rwa [getElem?_snoc_lt (by omega)]⟩
      · exact Or.inr (Or.inl ⟨j, hji, tj, bs, er, by rwa [getElem?_snoc_lt (by omega)], hrec,
          by rwa [hproj'], by rwa [hproj']⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨j, hji, tj, ie, by rwa [getElem?_snoc_lt (by omega)], hhard,
          by rwa [take_snoc_le tr e (by omega)]⟩))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨j, hji, tj, by rwa [getElem?_snoc_lt (by omega)],
          by rwa [take_snoc_le tr e (by omega), take_snoc_le tr e (by omega)]⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨j, hji, tj, by rwa [getElem?_snoc_lt (by omega)]⟩))))
      · have hjl := TcpProtoSpec.lt_of_inResponse hji
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨j,
          by rw [TcpProtoSpec.inResponse_append tr [e] j i (by omega)]; exact hji, xr, mr,
          by rwa [getElem?_snoc_lt (by omega)], by rwa [take_snoc_le tr e (by omega)]⟩))))
    -- RefusedOk
    · exact icmpForallPrefixesSnoc hRefused trivial
    -- CloseCallOk
    · refine ⟨fun i ti hi => ?_, fun i ti hi hlv hph => ?_⟩
      · have hilt := lt_of_getElem?_snoc_ne hi (by simp [e])
        rw [getElem?_snoc_lt hilt] at hi
        obtain ⟨j, tj, hij, hj, hlv⟩ := hCloseCall.1 i ti hi
        exact ⟨j, tj, hij, by rwa [getElem?_snoc_lt (by omega)], by rwa [take_snoc_le tr e (by omega)]⟩
      · have hilt := lt_of_getElem?_snoc_ne hi (by simp [e])
        rw [getElem?_snoc_lt hilt] at hi
        rw [take_snoc_le tr e (by omega)] at hlv hph ⊢
        obtain ⟨hi1, hi2⟩ := hNoClose i ti hi hlv hph
        refine ⟨fun _ => ?_, fun hq _ => ?_⟩
        · obtain ⟨k, tk, hir, hk⟩ := (hCloseCall.2 i ti hi hlv hph).1 hi1
          have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
          exact ⟨k, tk, by rwa [inResponse_snoc_le tr e (by omega)], by rwa [getElem?_snoc_lt hklt]⟩
        · obtain ⟨k, tk, hir, hk⟩ := (hCloseCall.2 i ti hi hlv hph).2 hq (hi2 hq)
          have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
          exact ⟨k, tk, by rwa [inResponse_snoc_le tr e (by omega)], by rwa [getElem?_snoc_lt hklt]⟩
    -- LossDetectedOk, SynRequiresOpenOk
    · exact icmpForallPrefixesSnoc hLossDet trivial
    · exact icmpForallPrefixesSnoc hSynReq trivial
    -- UserTimeoutOk
    · refine ⟨fun i ti hi hexp => ?_, fun i ti hi hexp _ => ?_⟩
      · have hilt := lt_of_getElem?_snoc_ne hi (by simp [e])
        rw [getElem?_snoc_lt hilt] at hi
        rw [take_snoc_le tr e (by omega)] at hexp
        have hi2 : i + 2 < tr.length := hNoUtExp i ti hi hexp
        refine ⟨fun _ => ?_, fun _ => ?_⟩
        · obtain ⟨k, tk, hir, hk, hns⟩ := (hUserTim.1 i ti hi hexp).1 (by omega)
          have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
          exact ⟨k, tk, by rwa [inResponse_snoc_le tr e (by omega)], by rwa [getElem?_snoc_lt hklt],
            fun j hij hjk x m => by rw [getElem?_snoc_lt (by omega)]; exact hns j hij hjk x m⟩
        · obtain ⟨k, tk, hir, hk⟩ := (hUserTim.1 i ti hi hexp).2 hi2
          have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
          exact ⟨k, tk, by rwa [inResponse_snoc_le tr e (by omega)], by rwa [getElem?_snoc_lt hklt]⟩
      · have hilt := lt_of_getElem?_snoc_ne hi (by simp [e])
        rw [getElem?_snoc_lt hilt] at hi
        rw [take_snoc_le tr e (by omega)] at hexp
        obtain ⟨k, tk, hk, hdisj⟩ := hNoUtClose i ti hi hexp
        have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
        refine ⟨k, tk, by rwa [getElem?_snoc_lt hklt], ?_⟩
        rcases hdisj with hir | ⟨j, te, hji, hj, hir1, hir2⟩
        · exact Or.inl (by rwa [inResponse_snoc_le tr e (by omega)])
        · exact Or.inr ⟨j, te, hji, by rwa [getElem?_snoc_lt (by omega)],
            by rwa [inResponse_snoc_le tr e (by omega)], by rwa [inResponse_snoc_le tr e (by omega)]⟩
    -- ReportSoundOk
    · intro i ti r hi
      have hilt := lt_of_getElem?_snoc_ne hi (by simp [e])
      rw [getElem?_snoc_lt hilt] at hi
      have hrs := hRepSound i ti r hi
      cases r with
      | closedNormally =>
        obtain ⟨j, tc, cl, hir, hj, hfin⟩ := hrs
        have hji := lt_of_inResponse hir
        exact ⟨j, tc, cl, by rwa [inResponse_snoc_le tr e (by omega)],
          by rwa [getElem?_snoc_lt (by omega)], hfin⟩
      | aborted =>
        rcases hrs with ⟨j, x, m, hir, hj, hact⟩ | ⟨j, tc, hir, hj⟩ | ⟨j, tc, hir, hj⟩ |
          ⟨j, tu, hir, hj⟩ | ⟨j, trc, hir, hj⟩
        · have hji := lt_of_inResponse hir
          exact Or.inl ⟨j, x, m, by rwa [inResponse_snoc_le tr e (by omega)],
            by rwa [getElem?_snoc_lt (by omega)], hact⟩
        · have hji := lt_of_inResponse hir
          exact Or.inr (Or.inl ⟨j, tc, by rwa [inResponse_snoc_le tr e (by omega)],
            by rwa [getElem?_snoc_lt (by omega)]⟩)
        · have hji := lt_of_inResponse hir
          exact Or.inr (Or.inr (Or.inl ⟨j, tc, by rwa [inResponse_snoc_le tr e (by omega)],
            by rwa [getElem?_snoc_lt (by omega)]⟩))
        · have hji := lt_of_inResponse hir
          exact Or.inr (Or.inr (Or.inr (Or.inl ⟨j, tu, by rwa [inResponse_snoc_le tr e (by omega)],
            by rwa [getElem?_snoc_lt (by omega)]⟩)))
        · have hji := lt_of_inResponse hir
          exact Or.inr (Or.inr (Or.inr (Or.inr ⟨j, trc, by rwa [inResponse_snoc_le tr e (by omega)],
            by rwa [getElem?_snoc_lt (by omega)]⟩)))
      | refused =>
        obtain ⟨j, x, m, hir, hj, hact, hph⟩ := hrs
        have hji := lt_of_inResponse hir
        exact ⟨j, x, m, by rwa [inResponse_snoc_le tr e (by omega)],
          by rwa [getElem?_snoc_lt (by omega)], hact,
          by rwa [take_snoc_le tr e (by omega)]⟩
      | closing =>
        obtain ⟨j, tu, hir, hj, hph, hq⟩ := hrs
        have hji := lt_of_inResponse hir
        exact ⟨j, tu, by rwa [inResponse_snoc_le tr e (by omega)],
          by rwa [getElem?_snoc_lt (by omega)], by rwa [take_snoc_le tr e (by omega)],
          by rwa [take_snoc_le tr e (by omega)]⟩
      | urgent n =>
        obtain ⟨j, x, m, hji, hire, hj, hact, hest, hfin, uOff, huo, hcu, hup, hn⟩ := hrs
        exact ⟨j, x, m, hji, by rwa [reactionEnd_snoc_icmp tr t err (by omega)],
          by rwa [getElem?_snoc_lt (by omega)], hact,
          by rwa [take_snoc_le tr e (by omega)], by rwa [take_snoc_le tr e (by omega)],
          uOff, by rwa [take_snoc_le tr e (by omega)], by rwa [take_snoc_le tr e (by omega)],
          by rwa [take_snoc_le tr e (by omega)], by rwa [take_snoc_le tr e (by omega)]⟩
      | icmp ipv6 typ code =>
        obtain ⟨j, t0, ie, hir, hj, h1, h2, h3, h4, h5⟩ := hrs
        have hji := lt_of_inResponse hir
        exact ⟨j, t0, ie, by rwa [inResponse_snoc_le tr e (by omega)],
          by rwa [getElem?_snoc_lt (by omega)], h1, h2, h3, h4,
          by rwa [take_snoc_le tr e (by omega)]⟩
      | excessiveRetransmission =>
        rw [take_snoc_le tr e (by omega)]; exact hrs
      | userTimeout =>
        rcases hrs with ⟨j, te, hir, hj, hexp⟩ | ⟨j, tc, hir, hj, hexp⟩
        · have hji := lt_of_inResponse hir
          exact Or.inl ⟨j, te, by rwa [inResponse_snoc_le tr e (by omega)],
            by rwa [getElem?_snoc_lt (by omega)], by rwa [take_snoc_le tr e (by omega)]⟩
        · have hji := lt_of_inResponse hir
          exact Or.inr ⟨j, tc, by rwa [inResponse_snoc_le tr e (by omega)],
            by rwa [getElem?_snoc_lt (by omega)], by rwa [take_snoc_le tr e (by omega)]⟩
      | abandoned n =>
        obtain ⟨j, x, m, hir, hj, hact, hrstq, hposq, hleq⟩ := hrs
        have hji := lt_of_inResponse hir
        exact ⟨j, x, m, by rwa [inResponse_snoc_le tr e (by omega)],
          by rwa [getElem?_snoc_lt (by omega)], hact, hrstq,
          by rwa [take_snoc_le tr e (by omega)],
          by rwa [take_snoc_le tr e (by omega)]⟩
    -- TimestampOfferOk
    · exact timestampOfferOk_snoc (fun _ _ h => absurd h (by simp [e]))
        (fun _ _ h => absurd h (by simp [e])) hTsOffer
    · exact hChallenge.snoc_nonReceive (fun _ _ h => nomatch h)
    · exact hIsn.snoc_nonSend (fun _ _ h => nomatch h)
  -- NoPendingEndpointObligations
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i x m hi hact
      have hilt := lt_of_getElem?_snoc_ne hi (by simp [e])
      rw [getElem?_snoc_lt hilt] at hi
      have := hNoReset i x m hi hact
      simp only [tr', List.length_append, List.length_singleton]; omega
    · intro i ti cl hi hfin
      have hilt := lt_of_getElem?_snoc_ne hi (by simp [e])
      rw [getElem?_snoc_lt hilt] at hi
      have := hNoClosed i ti cl hi hfin
      simp only [tr', List.length_append, List.length_singleton]; omega
    · intro i x m hi hact
      dsimp only
      intro hest hfin uOff huo hcu hup
      have hilt := lt_of_getElem?_snoc_ne hi (by simp [e])
      rw [getElem?_snoc_lt hilt] at hi
      rw [take_snoc_le tr e (by omega)] at hest hfin huo hcu hup ⊢
      obtain ⟨k, tk, n, hik, hkre, hk, hn⟩ := hNoUrg i x m hi hact hest hfin uOff huo hcu hup
      have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
      exact ⟨k, tk, n, hik, by rwa [reactionEnd_snoc_icmp tr t err hilt],
        by rwa [getElem?_snoc_lt hklt], hn⟩
    · intro i ti ie hi hsoft hinf hron
      by_cases hilt : i < tr.length
      · rw [getElem?_snoc_lt hilt] at hi
        rw [take_snoc_le tr e (by omega)] at hinf hron
        have := hNoIcmp i ti ie hi hsoft hinf hron
        simp only [tr', List.length_append, List.length_singleton]; omega
      · exfalso
        have hlen : i < tr.length + 1 := by
          have := (List.getElem?_eq_some_iff.mp hi).1; simpa [tr'] using this
        have hieq : i = tr.length := by omega
        subst hieq
        rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero] at hi
        obtain ⟨rfl, rfl⟩ := Entry.icmp.inj (Option.some.inj hi)
        rw [take_snoc_le tr e (Nat.le_refl _), List.take_length] at hinf hron
        rw [hquiet hsoft hinf] at hron
        cases hron
    · intro i ti hi hlv hph
      have hilt := lt_of_getElem?_snoc_ne hi (by simp [e])
      rw [getElem?_snoc_lt hilt] at hi
      rw [take_snoc_le tr e (by omega)] at hlv hph ⊢
      obtain ⟨h1, h2⟩ := hNoClose i ti hi hlv hph
      simp only [tr', List.length_append, List.length_singleton]
      exact ⟨by omega, fun hq => by have := h2 hq; omega⟩
    · intro i ti hi y heo r2 hr2 hreach hpa
      have hilt := lt_of_getElem?_snoc_ne hi (by simp [e])
      rw [getElem?_snoc_lt hilt] at hi
      rw [take_snoc_le tr e (by omega)] at heo hr2 hreach hpa
      have := hNoR2 i ti hi y heo r2 hr2 hreach hpa
      simp only [tr', List.length_append, List.length_singleton]; omega
    · intro i ti y hi hep
      have hilt := lt_of_getElem?_snoc_ne hi (by simp [e])
      rw [getElem?_snoc_lt hilt] at hi
      rw [take_snoc_le tr e (by omega)] at hep ⊢
      obtain ⟨k, tk, cv, hik, hkre, hk, hle⟩ := hNoLoss1 i ti y hi hep
      have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
      exact ⟨k, tk, cv, hik, by rwa [reactionEnd_snoc_icmp tr t err hilt],
        by rwa [getElem?_snoc_lt hklt], hle⟩
    · intro i x m hi hrep
      have hilt := lt_of_getElem?_snoc_ne hi (by simp [e])
      rw [getElem?_snoc_lt hilt] at hi
      rw [take_snoc_le tr e (by omega)] at hrep
      obtain ⟨k, tk, cv, hik, hkre, hk, hle⟩ := hNoRepairs i x m hi hrep
      have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
      exact ⟨k, tk, cv, hik, by rwa [reactionEnd_snoc_icmp tr t err hilt],
        by rwa [getElem?_snoc_lt hklt], hle⟩
    · intro i ti y hi
      dsimp only
      intro hdisj
      have hilt := lt_of_getElem?_snoc_ne hi (by simp [e])
      rw [getElem?_snoc_lt hilt] at hi
      rw [take_snoc_le tr e (by omega)] at hdisj ⊢
      obtain ⟨k, tk, cv, pc, hik, hkre, hk, hpc, h1, h2, h3, h4⟩ := hNoLoss2 i ti y hi hdisj
      have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
      exact ⟨k, tk, cv, pc, hik, by rwa [reactionEnd_snoc_icmp tr t err hilt],
        by rwa [getElem?_snoc_lt hklt], hpc, h1, h2, h3, h4⟩
    · intro i j s n x m hij hi hj hss honce hout hsampling
      have hjlt := lt_of_getElem?_snoc_ne hj (by simp [e])
      have hilt : i < tr.length := by omega
      rw [getElem?_snoc_lt hilt] at hi; rw [getElem?_snoc_lt hjlt] at hj
      rw [take_snoc_le tr e (by omega)] at hss
      rw [take_snoc_le tr e (by omega)] at honce
      rw [take_snoc_le tr e (by omega), take_snoc_le tr e (by omega)] at hout
      have hsamp := (rttSamplingPossible_append a tr [e] i j hjlt).mp hsampling
      obtain ⟨k, hik, hkre, tk, r, hk⟩ := hNoRtt i j s n x m hij hi hj hss honce hout hsamp
      have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
      exact ⟨k, hik, by rwa [reactionEnd_snoc_icmp tr t err hjlt], tk, r, by rwa [getElem?_snoc_lt hklt]⟩
    · intro i ti hi hexp
      have hilt := lt_of_getElem?_snoc_ne hi (by simp [e])
      rw [getElem?_snoc_lt hilt] at hi
      rw [take_snoc_le tr e (by omega)] at hexp
      have := hNoUtExp i ti hi hexp
      simp only [tr', List.length_append, List.length_singleton]; omega
    · intro i ti hi hexp
      have hilt := lt_of_getElem?_snoc_ne hi (by simp [e])
      rw [getElem?_snoc_lt hilt] at hi
      rw [take_snoc_le tr e (by omega)] at hexp
      obtain ⟨k, tk, hk, hdisj⟩ := hNoUtClose i ti hi hexp
      have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
      refine ⟨k, tk, by rwa [getElem?_snoc_lt hklt], ?_⟩
      rcases hdisj with hir | ⟨j, te, hji, hj, hir1, hir2⟩
      · exact Or.inl (by rwa [inResponse_snoc_le tr e (by omega)])
      · exact Or.inr ⟨j, te, hji, by rwa [getElem?_snoc_lt (by omega)],
          by rwa [inResponse_snoc_le tr e (by omega)], by rwa [inResponse_snoc_le tr e (by omega)]⟩

/-- One own event of an existing record's live incarnation, read against the
records before it (the single-event form of `hostReads_append2_existing_conn`). -/
private theorem hostReads_snoc_existing_conn {Secret M : Type}
    {cfgOf : Secret → LocalConfig} {secret : Secret} {tolPpm : Nat} {cfg : EndpointConfig}
    {log : List (HostEv M)} {cs : Nat → List (Inc M)}
    (hreads : HostReads cfgOf secret tolPpm cfg log cs)
    (nm : Nat) (x1 : Tagged M) (init : List (Inc M)) (inc : Inc M)
    (hmem : nm ∈ names log)
    (hcs_nm : cs nm = init ++ [inc])
    (hend_ns : ended (({ inc with own := inc.own ++ [x1.ev] } : Inc M).proto) = true →
      nextStart ({ inc with own := inc.own ++ [x1.ev] } : Inc M).toConn = .fresh)
    (hreop : IncReopens cfgOf secret tolPpm (init ++ [{ inc with own := inc.own ++ [x1.ev] }]))
    (htag1 : TagOk inc.pair x1)
    (hok : ({ inc with own := inc.own ++ [x1.ev] } : Inc M).Ok cfgOf secret tolPpm cfg)
    (hev1 : EvOk cs log (.conn nm x1))
    (hno1 : x1.ev.isOpen = false)
    (htime1 : ∀ a ∈ log, ∀ ta tb, a.time = some ta → x1.ev.time = some tb → ta ≤ tb)
    (huniq_tcb1 : ∀ nm' p, nm' ≠ nm →
      p ∈ (stateOf (init ++ [{ inc with own := inc.own ++ [x1.ev] }])
        ((subLog nm log).length + 1) (awaitsAt nm log)).tcbs →
      p ∉ (recordAt cs log nm').tcbs) :
    HostReads cfgOf secret tolPpm cfg (log ++ [.conn nm x1])
      (fun n => if n = nm then init ++ [{ inc with own := inc.own ++ [x1.ev] }] else cs n) := by
  obtain ⟨hrecs, hev_all, hopen_ok, huniq_all, hact_all, hlis_all, hto_listen, hpw⟩ := hreads
  set inc' : Inc M := { inc with own := inc.own ++ [x1.ev] }
  set cs' : Nat → List (Inc M) := fun n => if n = nm then init ++ [inc'] else cs n
  have hrec_nm := hrecs nm hmem
  rw [hcs_nm] at hrec_nm
  obtain ⟨hfirst, hlink, hplink, _, _, hflat, hpw_sub, htag_sub, hok_sub⟩ := hrec_nm
  have htot : (subLog nm log).length = totalOwn (init ++ [inc]) := by
    have hlen := congrArg List.length hflat
    simpa [totalOwn] using hlen
  have hstate_le : ∀ k, k ≤ totalOwn (init ++ [inc]) → ∀ aw,
      stateOf (init ++ [inc']) k aw = stateOf (init ++ [inc]) k aw := by
    intro k hk aw
    unfold stateOf
    by_cases hlt : k < totalOwn init
    · rw [current_append_left init [inc'] hlt, current_append_left init [inc] hlt]
    · have hge : totalOwn init ≤ k := by omega
      rw [current_append_right init [inc'] (by simp) hge,
          current_append_right init [inc] (by simp) hge]
      simp only [current]
      have hkle : k - totalOwn init ≤ inc.own.length := by
        rw [totalOwn_append, totalOwn_cons, totalOwn_nil] at hk; omega
      simp [inc', List.take_append_of_le_length hkle]
  have hrec_pre : ∀ k, k ≤ log.length → ∀ n,
      recordAt cs' (log.take k) n = recordAt cs (log.take k) n := by
    intro k _ n
    unfold recordAt
    by_cases hn : n = nm
    · subst n
      simp only [cs', ↓reduceIte, hcs_nm]
      have hle : (subLog nm (log.take k)).length ≤ totalOwn (init ++ [inc]) := by
        rw [← htot]; exact subLog_length_take_le nm log k
      exact hstate_le _ hle (awaitsAt nm (log.take k))
    · simp [cs', hn]
  have hheld_pre : ∀ k, k ≤ log.length → held cs' (log.take k) = held cs (log.take k) := by
    intro k hk
    unfold held
    congr 1
    · apply List.flatMap_congr; intro n _; rw [hrec_pre k hk n]
    · apply List.flatMap_congr; intro n _; rw [hrec_pre k hk n]
  have hkey_pre (pre : List (HostEv M)) (n : Nat)
      (hn : n = nm → (subLog n pre).length ≤ totalOwn (init ++ [inc])) :
      (current (cs' n) (subLog n pre).length).map TcpLayerTopHandshakeHostLog.hardIcmpKey =
        (current (cs n) (subLog n pre).length).map TcpLayerTopHandshakeHostLog.hardIcmpKey := by
    by_cases heq : n = nm
    · subst n
      simp only [cs', ↓reduceIte, hcs_nm, inc']
      exact TcpLayerTopHandshakeHostLog.hardIcmpKey_current_snoc_own_extend_le init inc x1.ev (hn rfl)
    · simp [cs', heq]
  have hts_pre (pre : List (HostEv M)) (n : Nat)
      (hn : n = nm → (subLog n pre).length ≤ totalOwn (init ++ [inc])) :
      tsForNewAt cs' pre n = tsForNewAt cs pre n := by
    have read (c : Nat → List (Inc M)) :
        tsForNewAt c pre n =
          (((current (c n) (subLog n pre).length).map TcpLayerTopHandshakeHostLog.hardIcmpKey).map
            (fun k => timestampOfferNow k.1 (entries k.2.2))).getD false := by
      unfold tsForNewAt
      cases current (c n) (subLog n pre).length <;> rfl
    rw [read cs', read cs, hkey_pre pre n hn]
  have hsub1 : subLog nm (log ++ [HostEv.conn nm x1]) = subLog nm log ++ [x1] :=
    subLog_snoc_eq nm log x1
  have haw1 : awaitsAt nm (log ++ [HostEv.conn nm x1]) = awaitsAt nm log :=
    awaitsAt_snoc_non_open nm log x1 hno1
  have blocked_old : ∀ n k, 1 ≤ k → k ≤ (subLog n log).length →
      ((∃ aw, awaitsAt n (hostPrefixAt n (log ++ [HostEv.conn nm x1]) k) = some aw ∧
        otherListenerAt cs' (hostPrefixAt n (log ++ [HostEv.conn nm x1]) k) n aw) ↔
       (∃ aw, awaitsAt n (hostPrefixAt n log k) = some aw ∧
        otherListenerAt cs (hostPrefixAt n log k) n aw)) := by
    intro n k positive bounded
    rw [hostPrefixAt_append_left n log [HostEv.conn nm x1] k positive bounded]
    obtain ⟨m, hm, historyPrefix⟩ := hostPrefixAt_eq_take n log k
    rw [historyPrefix]
    constructor
    · rintro ⟨aw, awaited, other, named, different, otherAw, member, overlap⟩
      exact ⟨aw, awaited, other, named, different, otherAw,
        by rwa [← hrec_pre m hm other], overlap⟩
    · rintro ⟨aw, awaited, other, named, different, otherAw, member, overlap⟩
      exact ⟨aw, awaited, other, named, different, otherAw,
        by rwa [hrec_pre m hm other], overlap⟩
  have hgetNew : ∀ i e, (log ++ [HostEv.conn nm x1])[i]? = some e → ¬ i < log.length →
      i = log.length ∧ e = HostEv.conn nm x1 := by
    intro i e hi hilt
    have hlen : i < log.length + 1 := by
      have := (List.getElem?_eq_some_iff.mp hi).1; simp at this; omega
    have hieq : i = log.length := by omega
    subst hieq
    simp only [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero,
      Option.some.injEq] at hi
    exact ⟨rfl, hi.symm⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  -- 1. RecReads
  · intro n hn
    rw [TcpLayerTopHandshakeHostLog.names_append] at hn
    by_cases hne : n = nm
    · subst n
      simp only [cs', ↓reduceIte, hsub1]
      refine ⟨?_, ?_, ?_, hreop, ?_, ?_, ?_, ?_, ?_⟩
      · cases init with
        | nil =>
          rcases hfirst with ⟨c, rest, heq, hst, hcr⟩
          simp only [List.nil_append, List.cons.injEq] at heq
          obtain ⟨rfl, rfl⟩ := heq
          exact ⟨inc', [], rfl, hst, hcr⟩
        | cons a ds =>
          rcases hfirst with ⟨c, rest, heq, hst, hcr⟩
          simp only [List.cons_append, List.cons.injEq] at heq
          obtain ⟨rfl, rfl⟩ := heq
          exact ⟨a, ds ++ [inc'], rfl, hst, hcr⟩
      · rw [List.map_append] at hlink ⊢
        have hstep : ∀ before (xs : List (Conn M)) (c : Conn M) (es : List (Ev M)),
            Linked before (xs ++ [c]) → Linked before (xs ++ [{ c with own := c.own ++ es }]) := by
          intro before xs
          induction xs generalizing before with
          | nil => intro _ _ _; simp [Linked]
          | cons a rest ih =>
            intro c es hl
            cases rest with
            | nil =>
              simp only [List.cons_append, List.nil_append, Linked] at hl ⊢
              exact ⟨⟨hl.1.1, hl.1.2.1, hl.1.2.2⟩, trivial⟩
            | cons b ds =>
              simp only [List.cons_append, Linked] at hl ⊢
              exact ⟨hl.1, ih (some a) c es hl.2⟩
        exact hstep none (init.map Inc.toConn) inc.toConn [x1.ev] hlink
      · have hpl : ∀ (xs : List (Inc M)) (c : Inc M) (es : List (Ev M)),
            PairsLinked (xs ++ [c]) → PairsLinked (xs ++ [{ c with own := c.own ++ es }]) := by
          intro xs
          induction xs with
          | nil => intro _ _ _; simp [PairsLinked]
          | cons a rest ih =>
            intro c es hl
            cases rest with
            | nil =>
              simp only [List.cons_append, List.nil_append, PairsLinked] at hl ⊢
              refine ⟨?_, trivial⟩
              rcases hl.1 with hp | ⟨hst, hne_own⟩
              · exact Or.inl hp
              · exact Or.inr ⟨hst, fun hnil => hne_own (List.append_eq_nil_iff.mp hnil).1⟩
            | cons b ds =>
              simp only [List.cons_append, PairsLinked] at hl ⊢
              exact ⟨hl.1, ih c es hl.2⟩
        exact hpl init inc [x1.ev] hplink
      · intro c hlast hend
        simp only [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _), List.getLast?_singleton,
          Option.some.injEq] at hlast
        subst hlast; exact Or.inl (hend_ns hend)
      · simp only [List.map_append, List.map_cons, List.map_nil, List.flatten_append,
          List.flatten_cons, List.flatten_nil, List.append_nil, inc'] at hflat ⊢
        rw [hflat, List.append_assoc]
      · simp only [List.map_append, List.map_cons, List.map_nil]
        rw [List.pairwise_append]
        refine ⟨hpw_sub, List.pairwise_singleton _ _, fun a ha b hb ta tb hta htb => ?_⟩
        obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ha
        have hxlog := mem_conn_of_mem_subLog hx
        rw [List.mem_singleton] at hb
        subst hb
        exact htime1 (HostEv.conn nm x) hxlog ta tb hta htb
      · intro k y hk
        by_cases hklt : k < (subLog nm log).length
        · rw [List.getElem?_append_left hklt] at hk
          obtain ⟨c, hc, ht⟩ := htag_sub k y hk
          by_cases hki : k < totalOwn init
          · rw [incAt_append_left init [inc] hki] at hc
            exact ⟨c, by rw [incAt_append_left init [inc'] hki]; exact hc, ht⟩
          · have hge : totalOwn init ≤ k := by omega
            rw [incAt_append_right init [inc] hge] at hc
            have hlt_own : k - totalOwn init < inc.own.length := by
              rw [htot, totalOwn_append, totalOwn_cons, totalOwn_nil] at hklt; omega
            simp only [incAt, hlt_own, ↓reduceIte, Option.some.injEq] at hc
            subst hc
            refine ⟨inc', ?_, ht⟩
            rw [incAt_append_right init [inc'] hge]
            have hlt_own' : k - totalOwn init < inc'.own.length := by simp [inc']; omega
            simp [incAt, hlt_own']
        · have hlen : k < (subLog nm log).length + 1 := by
            have := (List.getElem?_eq_some_iff.mp hk).1; simp at this; omega
          have hge : totalOwn init ≤ k := by rw [htot, totalOwn_append, totalOwn_cons, totalOwn_nil] at hklt; omega
          have hlt' : k - totalOwn init < inc'.own.length := by
            rw [htot, totalOwn_append, totalOwn_cons, totalOwn_nil] at hlen; simp [inc']; omega
          have hinc' : incAt (init ++ [inc']) k = some inc' := by
            rw [incAt_append_right init [inc'] hge]; simp [incAt, hlt']
          have hk1 : k = (subLog nm log).length := by omega
          subst hk1; simp at hk; subst hk; exact ⟨inc', hinc', htag1⟩
      · intro c hc
        rw [List.mem_append, List.mem_singleton] at hc
        rcases hc with hi | rfl
        · exact hok_sub c (List.mem_append_left _ hi)
        · exact hok
    · simp only [cs', hne, ↓reduceIte]
      rw [subLog_snoc_ne (Ne.symm hne)]
      have hmem_n : n ∈ names log := by
        rw [List.mem_append] at hn
        rcases hn with h | h
        · exact h
        · simp [names] at h; exact absurd h hne
      exact hrecs n hmem_n
  -- 2. EvOk
  · intro i e hi
    by_cases hilt : i < log.length
    · rw [List.getElem?_append_left hilt] at hi
      rw [List.take_append_of_le_length (by omega)]
      have bounded (n : Nat) (eq : n = nm) :
          (subLog n (log.take i)).length ≤ totalOwn (init ++ [inc]) := by
        subst n
        rw [← htot]
        exact subLog_length_take_le nm log i
      exact TcpLayerTopHandshakeHostLog.evOk_congr (hheld_pre i (by omega)).symm
        (fun n _ => (hrec_pre i (by omega) n).symm)
        (fun n _ _ => (hrec_pre i (by omega) n).symm)
        (fun n _ => (hts_pre _ n (bounded n)).symm)
        (fun n _ _ => (hts_pre _ n (bounded n)).symm)
        (fun n _ _ => (hkey_pre _ n (bounded n)).symm)
        (hev_all i e hi)
    · obtain ⟨rfl, rfl⟩ := hgetNew i e hi hilt
      rw [List.take_append_of_le_length (Nat.le_refl _), List.take_length]
      have hheld_full : held cs' log = held cs log := by
        simpa [List.take_length] using hheld_pre log.length (Nat.le_refl _)
      have hrec_full : ∀ n, recordAt cs' log n = recordAt cs log n := fun n => by
        simpa [List.take_length] using hrec_pre log.length (Nat.le_refl _) n
      have bounded (n : Nat) (eq : n = nm) :
          (subLog n log).length ≤ totalOwn (init ++ [inc]) := by
        subst n
        rw [htot]
      exact TcpLayerTopHandshakeHostLog.evOk_congr hheld_full.symm
        (fun n _ => (hrec_full n).symm) (fun n _ _ => (hrec_full n).symm)
        (fun n _ => (hts_pre _ n (bounded n)).symm)
        (fun n _ _ => (hts_pre _ n (bounded n)).symm)
        (fun n _ _ => (hkey_pre _ n (bounded n)).symm) hev1
  -- 3. IncHostOpenOk
  · refine ⟨?_, ?_⟩
    · intro i n y hi hpass j hji y' hj
      by_cases hilt : i < log.length
      · rw [List.getElem?_append_left hilt] at hi
        rw [List.getElem?_append_left (by omega)] at hj
        exact hopen_ok.1 i n y hi hpass j hji y' hj
      · exfalso
        obtain ⟨-, he⟩ := hgetNew i _ hi hilt
        simp only [HostEv.conn.injEq] at he
        obtain ⟨-, rfl⟩ := he
        rcases hpass with ⟨t0, la, hy⟩
        rw [hy] at hno1; simp [Ev.isOpen] at hno1
    · intro i t0 l la hi
      have hilt : i < log.length := by
        by_contra hge
        obtain ⟨-, he⟩ := hgetNew i _ hi hge
        cases he
      rw [List.getElem?_append_left hilt] at hi
      rw [List.take_append_of_le_length (Nat.le_of_lt hilt)]
      obtain ⟨n, hn, c, evs, hcur, hend, hns, hnr, hdisj⟩ := hopen_ok.2 i t0 l la hi
      by_cases hne : n = nm
      · subst n
        simp only [cs', ↓reduceIte]
        have hle : (subLog nm (log.take i)).length ≤ totalOwn (init ++ [inc]) := by
          rw [← htot]; exact subLog_length_take_le nm log i
        rw [hcs_nm] at hcur
        by_cases hlt_init : (subLog nm (log.take i)).length < totalOwn init
        · rw [current_append_left init [inc] hlt_init] at hcur
          exact ⟨nm, hn, c, evs, by simp only [↓reduceIte]; rw [current_append_left init [inc'] hlt_init]; exact hcur, hend, hns, hnr, hdisj⟩
        · have hge_init : totalOwn init ≤ (subLog nm (log.take i)).length := by omega
          rw [current_append_right init [inc] (by simp) hge_init] at hcur
          simp only [current, Option.some.injEq, Prod.mk.injEq] at hcur
          obtain ⟨rfl, rfl⟩ := hcur
          have hkle : (subLog nm (log.take i)).length - totalOwn init ≤ inc.own.length := by
            rw [totalOwn_append, totalOwn_cons, totalOwn_nil] at hle; omega
          refine ⟨nm, hn, inc', _, ?_, hend, hns, hnr, hdisj⟩
          simp only [↓reduceIte]
          rw [current_append_right init [inc'] (by simp) hge_init]
          simp [current, inc', List.take_append_of_le_length hkle]
      · exact ⟨n, hn, c, evs, by simpa [cs', hne] using hcur, hend, hns, hnr, hdisj⟩
  -- 4. TcbUnique
  · intro k n1 n2 p hne h1 h2
    by_cases hk : k ≤ log.length
    · rw [List.take_append_of_le_length hk] at h1 h2
      rw [hrec_pre k hk n1] at h1
      rw [hrec_pre k hk n2] at h2
      exact huniq_all k n1 n2 p hne h1 h2
    · have htk : (log ++ [HostEv.conn nm x1]).take k = log ++ [HostEv.conn nm x1] :=
        List.take_of_length_le (by simp; omega)
      have hrec_other : ∀ n, n ≠ nm →
          recordAt cs' ((log ++ [HostEv.conn nm x1]).take k) n = recordAt cs log n := by
        intro n hnn
        unfold recordAt; simp only [cs', hnn, ↓reduceIte]
        rw [htk, subLog_snoc_ne (Ne.symm hnn), awaitsAt_snoc_ne (Ne.symm hnn)]
      have hrec_self :
          recordAt cs' ((log ++ [HostEv.conn nm x1]).take k) nm =
            stateOf (init ++ [inc']) ((subLog nm log).length + 1) (awaitsAt nm log) := by
        unfold recordAt; simp only [cs', ↓reduceIte]
        rw [htk, hsub1, haw1]; simp
      by_cases hn1 : n1 = nm
      · subst hn1
        rw [hrec_self] at h1
        rw [hrec_other n2 (Ne.symm hne)] at h2
        exact huniq_tcb1 n2 p (Ne.symm hne) h1 h2
      · by_cases hn2 : n2 = nm
        · subst hn2
          rw [hrec_other n1 hn1] at h1
          rw [hrec_self] at h2
          exact huniq_tcb1 n1 p hn1 h2 h1
        · rw [hrec_other n1 hn1] at h1
          rw [hrec_other n2 hn2] at h2
          have := huniq_all log.length n1 n2 p hne
          rw [List.take_length] at this
          exact this h1 h2
  -- 5. ActiveOpenUnique
  · intro i n x t l b r p hi hx hp n' hne'
    by_cases hilt : i < log.length
    · rw [List.getElem?_append_left hilt] at hi
      rw [List.take_append_of_le_length (by omega), hrec_pre i (by omega) n']
      rw [List.take_append_of_le_length (by omega)] at hp
      have hp' : x.pair = some p ∨ ∃ c, incAt (cs n) (subLog n (log.take i)).length = some c ∧ c.pair = p := by
        rcases hp with h | ⟨c, hc, hcp⟩
        · exact Or.inl h
        · right
          by_cases hnn : n = nm
          · subst hnn
            simp only [cs', ↓reduceIte] at hc
            rw [hcs_nm]
            have hlt_tot : (subLog n (log.take i)).length < totalOwn (init ++ [inc]) := by
              rw [← htot]
              have hsplit : log = log.take i ++ HostEv.conn n x :: log.drop (i + 1) := by
                have hget : log[i] = HostEv.conn n x := Option.some.inj (by rwa [List.getElem?_eq_getElem hilt] at hi)
                conv_lhs => rw [← List.take_append_drop i log, List.drop_eq_getElem_cons hilt, hget]
              conv_rhs => rw [hsplit, TcpLayerTopHandshakeHostLog.subLog_append]
              simp [subLog]
            by_cases hki : (subLog n (log.take i)).length < totalOwn init
            · rw [incAt_append_left init [inc'] hki] at hc
              exact ⟨c, by rw [incAt_append_left init [inc] hki]; exact hc, hcp⟩
            · have hge : totalOwn init ≤ (subLog n (log.take i)).length := by omega
              rw [incAt_append_right init [inc'] hge] at hc
              have hlt_own : (subLog n (log.take i)).length - totalOwn init < inc.own.length := by
                rw [totalOwn_append, totalOwn_cons, totalOwn_nil] at hlt_tot; omega
              have hlt_own' : (subLog n (log.take i)).length - totalOwn init < inc'.own.length := by
                simp [inc']; omega
              simp only [incAt, hlt_own', ↓reduceIte, Option.some.injEq] at hc
              subst hc
              exact ⟨inc, by rw [incAt_append_right init [inc] hge]; simp [incAt, hlt_own], hcp⟩
          · simp only [cs', hnn, ↓reduceIte] at hc
            exact ⟨c, hc, hcp⟩
      exact hact_all i n x t l b r p hi hx hp' n' hne'
    · exfalso
      obtain ⟨-, he⟩ := hgetNew i _ hi hilt
      simp only [HostEv.conn.injEq] at he
      obtain ⟨-, rfl⟩ := he
      rw [hx] at hno1; simp [Ev.isOpen] at hno1
  -- 6. ListenUnique
  · intro k n1 n2 aw1 aw2 different member1 member2
    by_cases before : k ≤ log.length
    · rw [List.take_append_of_le_length before, hrec_pre k before n1] at member1
      rw [List.take_append_of_le_length before, hrec_pre k before n2] at member2
      exact hlis_all k n1 n2 aw1 aw2 different member1 member2
    · have noPassive1 : ∀ t la, x1.ev ≠ .entry (.user t (.openPassive la)) := by
        intro t la same
        rw [same] at hno1
        cases hno1
      have historyPrefix : (log ++ [HostEv.conn nm x1]).take k = log ++ [HostEv.conn nm x1] :=
        List.take_of_length_le (by simp; omega)
      have oldMember : ∀ n w,
          w ∈ (recordAt cs' ((log ++ [HostEv.conn nm x1]).take k) n).listening →
          w ∈ (recordAt cs (log.take log.length) n).listening := by
        intro n w member
        rw [List.take_length]
        rw [historyPrefix] at member
        by_cases same : n = nm
        · subst n
          have oldRecord : recordAt cs log nm =
              stateOf (init ++ [inc]) (totalOwn (init ++ [inc])) (awaitsAt nm log) := by
            simp only [recordAt, hcs_nm, htot]
          rw [oldRecord]
          simp only [recordAt, cs', ↓reduceIte] at member
          rw [hsub1, List.length_append, List.length_singleton, htot, haw1] at member
          exact listening_snoc_extend_sub init inc x1.ev (awaitsAt nm log) (awaitsAt nm log)
            noPassive1 (fun _ => rfl) w member
        · have otherRecord : recordAt cs' (log ++ [HostEv.conn nm x1]) n = recordAt cs log n := by
            unfold recordAt
            simp only [cs', same, ↓reduceIte]
            rw [subLog_snoc_ne (Ne.symm same), awaitsAt_snoc_ne (Ne.symm same)]
          rw [otherRecord] at member
          exact member
      exact hlis_all log.length n1 n2 aw1 aw2 different
        (oldMember n1 aw1 member1) (oldMember n2 aw2 member2)
  -- 7. ToListen
  · intro n named idx current member ended next
    have oldNamed : n ∈ names log := by
      rw [TcpLayerTopHandshakeHostLog.names_append] at named
      rcases List.mem_append.mp named with named | named
      · exact named
      · simp only [names, List.mem_cons, List.not_mem_nil, or_false] at named
        subst named; exact hmem
    have oldReads := hrecs n oldNamed
    by_cases same : n = nm
    · subst n
      simp only [cs', ↓reduceIte] at member ⊢
      by_cases previous : idx < init.length
      · have oldMember : (init ++ [inc])[idx]? = some current := by
          rw [List.getElem?_append_left previous]
          rwa [List.getElem?_append_left previous] at member
        have takeSame : (init ++ [inc']).take (idx + 1) = (init ++ [inc]).take (idx + 1) := by
          rw [List.take_append_of_le_length (by omega), List.take_append_of_le_length (by omega)]
        obtain ⟨positive, bounded⟩ := toListen_k_bounds (subLog nm log) (init ++ [inc])
          idx current hfirst hlink hflat oldMember ended
        have blocked := blocked_old nm _ positive bounded
        have original := hto_listen nm hmem idx current (by rw [hcs_nm]; exact oldMember) ended next
        rw [hcs_nm] at original
        rw [takeSame]
        dsimp only at original ⊢
        by_cases successor : idx + 1 < init.length
        · rw [List.getElem?_append_left successor] at original ⊢
          cases following : init[idx + 1]? with
          | none => rw [following] at original; exact blocked.mpr original
          | some followingInc =>
            rw [following] at original
            exact ⟨original.1.trans blocked.symm, original.2.trans (not_congr blocked.symm)⟩
        · have boundary : idx + 1 = init.length := by omega
          have oldLast : (init ++ [inc])[idx + 1]? = some inc := by
            rw [boundary, List.getElem?_append_right (le_refl _), Nat.sub_self]; rfl
          have newLast : (init ++ [inc'])[idx + 1]? = some inc' := by
            rw [boundary, List.getElem?_append_right (le_refl _), Nat.sub_self]; rfl
          rw [oldLast] at original
          rw [newLast]
          exact ⟨original.1.trans blocked.symm, original.2.trans (not_congr blocked.symm)⟩
      · have boundary : idx = init.length := by
          have shorter := (List.getElem?_eq_some_iff.mp member).1
          simp only [List.length_append, List.length_singleton] at shorter
          omega
        subst idx
        rw [List.getElem?_append_right (le_refl _), Nat.sub_self] at member
        simp only [List.getElem?_cons_zero, Option.some.injEq] at member
        subst current
        cases (hend_ns ended).symm.trans next
    · have sameRows : cs' n = cs n := by simp [cs', same]
      rw [sameRows] at member ⊢
      obtain ⟨positive, bounded⟩ := toListen_k_bounds (subLog n log) (cs n) idx current
        oldReads.1 oldReads.2.1 oldReads.2.2.2.2.2.1 member ended
      have blocked := blocked_old n _ positive bounded
      have original := hto_listen n oldNamed idx current member ended next
      dsimp only at original ⊢
      cases following : (cs n)[idx + 1]? with
      | none => rw [following] at original; exact blocked.mpr original
      | some followingInc =>
        rw [following] at original
        exact ⟨original.1.trans blocked.symm, original.2.trans (not_congr blocked.symm)⟩
  -- 8. Pairwise times
  · rw [List.pairwise_append]
    refine ⟨hpw, List.pairwise_singleton _ _, fun a ha b hb ta tb hta htb => ?_⟩
    rw [List.mem_singleton] at hb
    subst hb
    exact htime1 a ha ta tb hta htb

/-! ## The row records over a matched ICMP note

The selected row of a matched ICMP error that keeps its connection changes only
its `changed` flag, its soft error and its reports, none of which the records
read; its log gains an `.icmp`, `.report` or `.congestion` entry, which is no
protocol event. -/

/-- One `.icmp`, `.report` or `.congestion` entry keeps the RTO state of the log. -/
theorem rtoAfter_snoc_icmp_note (p : RtoProfile) (a : Agreed) (tr : List (Entry Msg))
    {e : Entry Msg} (he : (∃ t ie, e = .icmp t ie) ∨ (∃ t r, e = .report t r) ∨ (∃ t c, e = .congestion t c)) :
    rtoAfter p a (tr ++ [e]) = rtoAfter p a tr := by
  unfold rtoAfter
  rw [prefixes_snoc, List.foldl_append]
  have hproj : proj (tr ++ [e]) = proj tr := by
    unfold proj
    rw [List.filterMap_append]
    rcases he with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> simp [Entry.event?]
  rcases he with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;>
    (dsimp only [List.foldl, rtoStep]; simp [hproj])

/-- **The row records over a matched ICMP note.** -/
theorem rowRecords_of_icmp_note {Bf Rn : Type}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwE : PoolProofs.Lawful eR eM} {row row' : conn.Conn Bf Rn} {inc inc' : Inc Msg}
    {e : Entry Msg} (ch : Bool) (se : Option fictionet_interface_datagrams.IcmpMessage)
    (rp : conn.Reports) (h : TcpLayerTopRowsInvPlus.RowRecords lwE row inc)
    (hshape : row' = { row with changed := ch, incarnation.soft_error := se, reports := rp })
    (he : (∃ t ie, e = .icmp t ie) ∨ (∃ t r, e = .report t r) ∨ (∃ t c, e = .congestion t c))
    (hag : inc'.agreed = inc.agreed) (hlog : entries inc'.log = entries inc.log ++ [e])
    (hcong : ∀ t c, e = .congestion t c → row.state ≠ .SynSent ∧ row.state ≠ .SynReceived) :
    TcpLayerTopRowsInvPlus.RowRecords lwE row' inc' := by
  subst hshape
  have hproto : inc'.proto = inc.proto := by
    change proj (entries inc'.log) = proj (entries inc.log)
    rw [hlog]
    unfold proj
    rw [List.filterMap_append]
    rcases he with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> simp [Entry.event?]
  have quiet : ∀ x ∈ [e], TcpLayerTopRowRecovery.Quiet x := by
    intro x hx
    rw [List.mem_singleton] at hx
    subst hx
    rcases he with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;>
      exact ⟨Or.inl rfl, fun _ => nofun, fun _ _ _ => nofun, fun _ _ => nofun⟩
  have notSent : ∀ z m, e ≠ .sent z m := by
    rcases he with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> exact fun _ _ => nofun
  have notPath : ∀ x ∈ [e], ∀ t n, x ≠ .wire (.pathMtuReduced t n) ∧ x ≠ .wire (.pathMtuConfirmed t n) := by
    intro x hx
    rw [List.mem_singleton] at hx
    subst hx
    rcases he with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> exact fun _ _ => ⟨nofun, nofun⟩
  have hrto : (rtoAfter tcpEndpointConfig.rto inc'.agreed (entries inc'.log)).estimate =
      (rtoAfter tcpEndpointConfig.rto inc.agreed (entries inc.log)).estimate := by
    rw [hag, hlog, rtoAfter_snoc_icmp_note _ _ _ he]
  exact TcpLayerTopRowsInvPlusSteps.rowRecords_of_append (es := [e])
    (noRed := fun st _ _ x hx => by
      rw [List.mem_singleton] at hx
      subst hx
      rcases he with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨t, c, rfl⟩
      · trivial
      · trivial
      · obtain ⟨h1, h2⟩ := hcong t c rfl
        rcases st with st | st
        · exact absurd st h1
        · exact absurd st h2) h rfl rfl rfl rfl
    (TcpLayerTopRowsInvPlusSteps.SendColdKept.of_eq rfl) rfl rfl rfl rfl rfl (Nat.le_refl _) rfl
    (fun st => TcpLayerTopRowReads.synSent_of_same h.2.1.syn_sent rfl rfl rfl rfl rfl rfl rfl
      (by rw [hag, hproto]; exact id) rfl rfl (Nat.le_refl _) rfl rfl rfl (by rw [hproto]; exact id)
      rfl rfl (fun o => TcpLayerTopRowReads.ourSynIss_of_same o rfl rfl (by rw [hproto])) rfl rfl
      id id id (fun _ => id) st)
    rfl rfl (by unfold TcpLayerTopRowReads.effProbeAny; rw [hag, hproto])
    (fun old => TcpLayerTopRowReads.crossingTaken_of_same old rfl rfl (by rw [hproto])
      (by rw [hproto]; exact id))
    (fun old => TcpLayerTopRowReads.crossingAwaited_of_same old rfl rfl (by rw [hproto])
      (by rw [hproto]; exact id))
    (fun old => TcpLayerTopRowRecovery.karnBefore_snoc old id rfl rfl rfl rfl hag hlog notSent)
    (fun old => TcpLayerTopRowRecovery.rtoEst_of_same old id rfl hrto)
    (fun old => TcpLayerTopRowRecovery.karnAfter_snoc old id rfl rfl rfl rfl hag hlog notSent)
    rfl rfl hag hlog quiet notPath (fun hm => by rw [hproto]; exact hm)
    rfl rfl rfl rfl rfl rfl id rfl rfl rfl rfl id rfl rfl rfl rfl rfl rfl

/-! ## Case 1/3: Matched ICMP the row keeps without a report (`[.host (.conn nm .icmp)]`)

The selected record logs the error it was sent (RFC 9293 §3.9.2.2 MUST-54,
"directing it to the connection that created the error"), also when it then
ignores it: a Source Quench (MUST-55), or a quoted sequence outside
SND.UNA..SND.NXT (RFC 5927 §4.1); or keeps an in-flight hard or soft error with
reports off (RFC 1122 §4.2.3.9, SHLD-20). -/

theorem arrive_icmp_matched_quiet {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s s' : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now eff : U64) (p : U8) (e : fictionet_interface_datagrams.Errored (Slice U8))
    (at_ : Usize) (row : conn.Conn Bf Rn) (msg : fictionet_interface_datagrams.IcmpMessage)
    (v6 ch : Bool) (se : Option fictionet_interface_datagrams.IcmpMessage)
    (hRel : TcpTopRel mem laws config key s l h)
    {cs : Nat → List (Inc Msg)}
    (hreads : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hrows : RowsInv mem laws config key s cs l)
    (hnb : NotBeforeInv mem laws s cs l) (hdue : DueInv mem laws s cs l)
    (heff : eff.val = max s.clock.val now.val)
    (harr : (tcpTakes mem).arrive s now (.Upward (.Error p e)) = ok (.Done, s'))
    (hslot : SlotSome mem s at_ row)
    (hft : HasFourTuple row.state)
    (hproto6 : (tcpErroredOf e).protocol = 6)
    (hqpair : icmpQuotedPair (tcpErroredOf e) = some (endsToPair row.ends))
    (hv6_eq : v6 = (tcpErroredOf e).ipv6)
    (hkind_eq : msg.kind.val = (tcpErroredOf e).type)
    (hcode_eq : msg.code.val = (tcpErroredOf e).code)
    {said : icmp.Reading}
    (reading : icmp.reading msg v6 = ok said)
    (hroute :
      (said = .Quench ∧ ch = row.changed ∧ se = row.soft_error) ∨
      (∃ (quoted_seq : U32) (pos : U64),
        (tcpErroredOf e).quotedSeq = some (UInt32.ofNat quoted_seq.val) ∧
        seq.lift_seq row.send.una quoted_seq = ok pos ∧
        (pos < row.send.una ∨ row.send.max ≤ pos) ∧
        ch = row.changed ∧ se = row.soft_error) ∨
      ((said = .Hard ∨ said = .Soft) ∧ row.settings.reports = .Off ∧ ch = true ∧ se = some msg) ∨
      ((tcpErroredOf e).soft = false ∧
        (∀ a pre limit, (tcpErroredOf e).pathMtuFeedback a pre limit = none) ∧
        ch = row.changed ∧ se = row.soft_error))
    (hrow' :
      s'.owed = s.owed ∧ s'.owed_start = s.owed_start ∧ s'.owed_len = s.owed_len ∧
      s'.key = s.key ∧ s'.turn = s.turn ∧ s'.prepared = s.prepared ∧ s'.built = s.built ∧
      (s'.reports_owed = true ∨ s'.reports_owed = s.reports_owed) ∧
      s'.advice_owed = s.advice_owed ∧
      s'.deferred_mask = s.deferred_mask ∧
      s'.deferred_at = s.deferred_at ∧ s'.clock = eff ∧
      mem.fictionet_corelayerRowsSelf_RowsConnInst.count s'.rows =
        mem.fictionet_corelayerRowsSelf_RowsConnInst.count s.rows ∧
      ∀ j, mem.fictionet_corelayerRowsSelf_RowsConnInst.row s'.rows j =
        if j = at_ then ok (some { row with changed := ch, incarnation.soft_error := se })
        else mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows j) :
    TcpLayerTopRowsInvPlus.ArriveOblRecords mem laws config key s cs l h now (.Upward (.Error p e)) := by
  let row' : conn.Conn Bf Rn := { row with changed := ch, incarnation.soft_error := se }
  obtain ⟨hf_o, hf_os, hf_ol, hf_k, hf_t, hf_p, hf_b, hf_ro, hf_ao, hf_dm, hf_da, hf_clk, hcnt_eq, hrow_eq⟩ := hrow'
  let r := tcpHostForm config.receive_bytes key
  let t := r.clock l now
  let ie : IcmpError Msg := tcpErroredOf e
  let nm : Nat := slotRecordId at_ row
  let xs : List LayerEv := [.below (.Upward (.Error p e))]
  have hclk_le : s.clock.val ≤ eff.val := by rw [heff]; exact Nat.le_max_left _ _
  have ht_eq_eff : t = eff.val := by rw [heff, hRel.clock_inv.clock_eq]; exact Nat.max_comm _ _
  have hle_lat : r.latest l ≤ t := Nat.le_max_right now.val (r.latest l)
  have hrep_owed_imp : s'.reports_owed = false → s.reports_owed = false := fun hf => by
    rcases hf_ro with ht | heq
    · rw [ht] at hf; cases hf
    · rwa [← heq]
  have hrep_owed_true : s.reports_owed = true → s'.reports_owed = true := fun ht => by
    rcases hf_ro with h | heq
    · exact h
    · rw [heq]; exact ht
  have hwf_i := hrows.slot_wf at_ row hslot
  have hf_i := hwf_i.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hft
  obtain ⟨inc, hinc_last, hrm, hgen_pos⟩ := hf_i.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hne_cl : row.state ≠ .Closed := by intro hcl; rw [hcl] at hft; exact hft
  have hcs_split : ∃ init, cs nm = init ++ [inc] := by
    cases hcs : cs nm with
    | nil => rw [hcs] at hinc_last; cases hinc_last
    | cons a rest =>
      rw [hcs] at hinc_last
      have hne : a :: rest ≠ [] := by simp
      have hgl : (a :: rest).getLast hne = inc := by
        rw [List.getLast?_eq_getLast_of_ne_nil hne] at hinc_last; exact Option.some.inj hinc_last
      exact ⟨(a :: rest).dropLast, by rw [← hgl, List.dropLast_append_getLast hne]⟩
  obtain ⟨init, hcs_nm⟩ := hcs_split
  let x1 : Tagged Msg := ⟨some inc.pair, none, .entry (.icmp t ie)⟩
  let ev1 : CallsEv Msg := .host (.conn nm x1)
  let es : List (CallsEv Msg) := [ev1]
  let inc' : Inc Msg := { inc with own := inc.own ++ [x1.ev] }
  let cs' : Nat → List (Inc Msg) := fun n => if n = nm then init ++ [inc'] else cs n
  have hthl : toHostLog (l ++ es) = toHostLog l ++ [.conn nm x1] := by
    rw [toHostLog_append]; rfl
  have hinc'_ent : entries inc'.log = entries inc.log ++ [.icmp t ie] := by
    show entries (inc.carried ++ (inc.own ++ [.entry (.icmp t ie)])) = _
    rw [← List.append_assoc, entries_snoc_icmp]; rfl
  have hinc'_proto : inc'.proto = inc.proto := by
    show proj (entries inc'.log) = proj (entries inc.log)
    rw [hinc'_ent, proj_snoc_icmp]
  have hinc_mem : inc ∈ cs nm := by rw [hcs_nm]; simp
  have hrec_nm := hreads.1 nm hrm.in_names
  obtain ⟨net, hnet, hev_ok, htrace⟩ := hrec_nm.2.2.2.2.2.2.2.2 inc hinc_mem
  have hht_le : ∀ a ∈ toHostLog l, ∀ ta, a.time = some ta → ta ≤ t := fun a ha ta hta =>
    Nat.le_trans (hRel.clock_inv.host_time_le a ha ta hta) (by rw [ht_eq_eff]; exact hclk_le)
  have hent_le : ∀ x ∈ entries inc.log, x.time ≤ t :=
    inc_entries_time_le hreads hrm.in_names hinc_mem hht_le
  have hcyc : seq.CYCLE.val = 4294967296 := by simp [seq.CYCLE]
  have hlim : seq.LIMIT.val = 4611686018427387904 := by simp [seq.LIMIT]
  -- The quote is outside the flight: the RFC 5927 check fails too.
  have houtside : ∀ (quoted_seq : U32) (pos : U64),
      ie.quotedSeq = some (UInt32.ofNat quoted_seq.val) →
      seq.lift_seq row.send.una quoted_seq = ok pos →
      (pos < row.send.una ∨ row.send.max ≤ pos) →
      ie.seqInFlight inc.agreed inc.proto = false := by
    intro quoted_seq pos hq hlift hout
    by_cases hsent : row.send.iss.val < row.send.max.val
    · obtain ⟨_, huna_eq, hnxt_eq, -, -⟩ := hrm.snd_sync hft hsent
      exact seqInFlight_eq_false_of_outside_lift huna_eq hnxt_eq hq
        (by have := hf_i.2.2.1; have := hf_i.2.2.2.1; have := hf_i.2.2.2.2.1; omega)
        (by have := hf_i.2.2.1; have := hf_i.2.2.2.1; omega)
        hf_i.2.2.2.2.2.1 hlift hout
    · have hnil := hrm.unsent_syn_no_syns hft (by have := hf_i.2.1; have := hf_i.2.2.1; have := hf_i.2.2.2.1; omega)
      have hnone := TcpProtoSpec.SendStream.iss_none_of_ourSyns_nil (a := inc.agreed) inc.proto hnil.1
      unfold IcmpError.seqInFlight
      simp [hnone]
  have hsoft_quench : said = .Quench → ie.soft = false := by
    intro hq
    rw [hq] at reading
    obtain ⟨hv4, hk4⟩ := icmp_reading_quench msg v6 reading
    have h1 : ie.ipv6 = false := hv6_eq.symm.trans hv4
    have h2 : ie.type = 4 := hkind_eq.symm.trans hk4
    unfold IcmpError.soft
    simp [h1, h2]
  have hquiet : ie.soft = true → ie.seqInFlight inc.agreed (proj (entries inc.log)) = true →
      reportsOn tcpEndpointConfig (entries inc.log) = false := by
    intro hsoft hinf
    rcases hroute with ⟨hq, -, -⟩ | ⟨qs, pos, hq, hlift, hout, -, -⟩ | ⟨-, hoff, -, -⟩ | ⟨quiet, -, -, -⟩
    · rw [hsoft_quench hq] at hsoft; cases hsoft
    · rw [show proj (entries inc.log) = inc.proto from rfl, houtside qs pos hq hlift hout] at hinf
      cases hinf
    · have h7 := hrm.settings_sync.2.2.2.2.2.2.1
      rw [hoff] at h7; exact h7
    · rw [quiet] at hsoft; cases hsoft
  have pmtu : IcmpPathMtuOk (tcpLocalConfigOf config.receive_bytes key) inc.agreed
      (entries inc.log ++ [.icmp t ie]) := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      _, _, _, _, _, _, _, ⟨_, oldPmtu⟩, _⟩ := htrace
    by_cases hmtu : ∃ mtu, said = .TooBig mtu
    · rcases hroute with ⟨hq, -, -⟩ | ⟨qs, pos, hq, hlift, hout, -, -⟩ | ⟨hhs, -, -, -⟩ | ⟨-, reject, -, -⟩
      · obtain ⟨mtu, hm⟩ := hmtu; rw [hm] at hq; cases hq
      · exact icmpPathMtuOk_snoc_of_outside_flight oldPmtu t ie (houtside qs pos hq hlift hout)
      · obtain ⟨mtu, hm⟩ := hmtu; rw [hm] at hhs; rcases hhs with h0 | h0 <;> cases h0
      · exact icmpPathMtuOk_append_icmp oldPmtu t ie []
          (fun i ti err => by cases i <;> simp)
          (by
            have noFeedback : ∀ a pre limit, ie.pathMtuFeedback a pre limit = none :=
              reject
            dsimp only
            rw [noFeedback]
            intro ti limit
            simp)
    · exact icmpPathMtuOk_append_from_non_mtu_reading oldPmtu t ie []
        msg v6 reading (fun mtu hm => hmtu ⟨mtu, hm⟩) hv6_eq hkind_eq hcode_eq
        (by intro i ti err; cases i <;> simp) (by intro ti limit; simp)
  obtain ⟨htrace', hno'⟩ := endpointTraceUntimed_and_noPending_snoc_icmp_quiet
    (tcpLocalConfigOf config.receive_bytes) key net 0 tcpEndpointConfig
    inc.agreed (entries inc.log) inc.start.isReopened t ie htrace hrm.no_pending_obl hent_le hquiet pmtu
  have hinc'_ok : inc'.Ok (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig := by
    refine ⟨net, hnet, fun z hz => ?_, by rw [hinc'_ent]; exact htrace'⟩
    rw [List.mem_append, List.mem_singleton] at hz
    rcases hz with h0 | rfl
    · exact hev_ok z h0
    · trivial
  have hreop' : IncReopens (tcpLocalConfigOf config.receive_bytes) key 0 (init ++ [inc']) := by
    have h0 := hrec_nm.2.2.2.1; rw [hcs_nm] at h0
    exact incReopens_snoc_same_proto init inc x1.ev hinc'_proto h0
  have hpair_eq : endsToPair row.ends = inc.pair := hrm.pair_eq hft
  have hrec_tcb : recordAt cs (toHostLog l) nm = ⟨[inc.pair], []⟩ := by
    rw [← hpair_eq]; exact recordAt_tcb hreads hrows hslot hft
  have hev1 : EvOk cs (toHostLog l) (.conn nm x1) := by
    refine ⟨inc.pair, hproto6, by rw [← hpair_eq]; exact hqpair, ?_, fun _ hq => Option.some.inj hq.symm⟩
    unfold Holds; rw [hrec_tcb]
  have htot : (subLog nm (toHostLog l)).length = totalOwn (init ++ [inc]) := by
    have hfl := congrArg List.length hrec_nm.2.2.2.2.2.1; rw [hcs_nm] at hfl; simpa [totalOwn] using hfl
  have hstate_same :
      stateOf (init ++ [inc']) ((subLog nm (toHostLog l)).length + 1) (awaitsAt nm (toHostLog l)) =
        recordAt cs (toHostLog l) nm := by
    unfold recordAt stateOf
    rw [hcs_nm]
    have hge_init : totalOwn init ≤ (subLog nm (toHostLog l)).length := by rw [htot, totalOwn_append]; omega
    rw [current_append_right init [inc'] (by simp) (by omega),
        current_append_right init [inc] (by simp) hge_init]
    have hsub : (subLog nm (toHostLog l)).length - totalOwn init = inc.own.length := by
      rw [htot, totalOwn_append, totalOwn_cons, totalOwn_nil]; omega
    have hsub_d : (subLog nm (toHostLog l)).length + 1 - totalOwn init = inc.own.length + 1 := by omega
    simp only [current, hsub, hsub_d, inc', List.take_length]
    have htk : (inc.own ++ [x1.ev]).take (inc.own.length + 1) = inc.own ++ [x1.ev] := by
      rw [List.take_append]; simp
    rw [htk]
    have hp1 : proj (entries (inc.carried ++ (inc.own ++ [x1.ev]))) = proj (entries (inc.carried ++ inc.own)) := by
      rw [← List.append_assoc, TcpLayerTopRecoverable.entries_append]
      simp [entries, proj, x1, Entry.event?]
    have hl1 : HostForm.listens (inc.carried ++ (inc.own ++ [x1.ev])) = HostForm.listens (inc.carried ++ inc.own) := by
      unfold HostForm.listens
      rw [← List.append_assoc, TcpLayerTopRecoverable.entries_append]
      simp [entries, x1, lastCall]
    have ha1 : HostForm.activeOpen (inc.carried ++ (inc.own ++ [x1.ev])) = HostForm.activeOpen (inc.carried ++ inc.own) := by
      unfold HostForm.activeOpen
      rw [← List.append_assoc, TcpLayerTopRecoverable.entries_append]
      simp [entries, x1, lastCall]
    simp [hp1, hl1, ha1]
  have hreads' : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig
      (toHostLog (l ++ es)) cs' := by
    rw [hthl]
    exact hostReads_snoc_existing_conn hreads nm x1 init inc hrm.in_names hcs_nm
      (fun hend => by rw [hinc'_proto, hrm.not_ended] at hend; cases hend)
      hreop'
      (by unfold TagOk Fits; refine ⟨fun _ hq => Option.some.inj hq.symm, fun _ => rfl,
            fun _ _ _ h => by simp [x1, Ev.ends] at h, by simp [x1, OpensOk, Ev.openCall]⟩)
      hinc'_ok hev1 rfl
      (fun a ha ta tb hta htb => by
        simp only [x1, Ev.time, Entry.time, Option.some.injEq] at htb; subst htb; exact hht_le a ha ta hta)
      (fun nm' p' hne hp => by
        rw [hstate_same] at hp
        have hu := hreads.2.2.2.1 (toHostLog l).length nm nm' p' (Ne.symm hne)
        simpa using hu (by simpa using hp))
  have hlat_eq : r.latest (l ++ es) = t := latest_append_const l es now (by simp [es]) (by
    intro e0 he0; simp only [es, List.mem_singleton] at he0
    subst he0; rfl)
  have hnd' : NonDecreasing (l ++ es) := nonDecreasing_snoc_ev hRel.clock_inv.non_decreasing rfl hle_lat
  have howed_eq : owedState (l ++ es) = owedState l := by
    unfold owedState; rw [owedFrom_append]
    cases owedFrom OwedState.empty l <;> rfl
  have hrep_eq : pendingReports (l ++ es) = pendingReports l := by
    unfold pendingReports; rw [pendingReportsFrom_append]; cases pendingReportsFrom [] l <;> rfl
  obtain ⟨prs, hprs_eq, hprs_nd, hprs_pend, hprs_mem⟩ := hRel.host_queue.pending_reports_match
  have hKept' : Kept r tcpReading (l ++ es) (h ++ xs) := by
    refine ⟨⟨⟨cs', hreads'⟩, by rw [howed_eq]; exact hRel.kept.allowed.2.1,
      by rw [hrep_eq]; exact hRel.kept.allowed.2.2.1, hnd',
      unmatchedIcmpOk_append hRel.kept.allowed.2.2.2.2.1 (by simp [es, ev1]),
      hostChallengeThrottleOk_without_host_limit rfl⟩, ?_, ?_, ?_, ?_⟩
    · rw [List.flatMap_append, hRel.kept.below, tookBelow_append, List.nil_append]
      simp [r, tcpHostForm, HostCalls.form, es, ev1, x1, xs, ie, CallsEv.below, HostEv.below,
        Tagged.below, TcpProtoSpec.Ev.below, hostBelowToCalls, tookBelow, tcpReading]
    · rw [List.flatMap_append, hRel.kept.above, tookAbove_append, List.nil_append]
      simp [r, tcpHostForm, HostCalls.form, es, ev1, x1, xs, CallsEv.above, HostEv.above,
        Tagged.above, TcpProtoSpec.Ev.above, tookAbove]
    · change List.Forall₂ tcpReading.up (ups (h ++ xs)) ((l ++ es).flatMap CallsEv.up)
      rw [ups_append, List.flatMap_append]
      exact forall₂_append hRel.kept.up (by
        simp [es, ev1, x1, xs, ups, Calls.Ev.asUp, CallsEv.up, HostEv.up, Tagged.up,
          TcpProtoSpec.Ev.up, TcpProtoSpec.Ev.isOpen])
    · change List.Forall₂ tcpReading.down (downs (h ++ xs)) ((l ++ es).flatMap CallsEv.down)
      rw [downs_append, List.flatMap_append]
      exact forall₂_append hRel.kept.down (by
        simp [es, ev1, x1, xs, downs, Calls.Ev.asDown, CallsEv.down, HostEv.down, Tagged.down,
          TcpProtoSpec.Ev.down])
  have hslot_cases : ∀ j rj, SlotSome mem s' j rj ↔
      (at_ = j ∧ row' = rj) ∨ (j ≠ at_ ∧ SlotSome mem s j rj) := by
    intro j rj; constructor
    · rintro ⟨n, hn, hj, hr⟩
      rw [hcnt_eq] at hn; rw [hrow_eq j] at hr
      by_cases hja : j = at_
      · subst j; simp only [↓reduceIte] at hr; exact Or.inl ⟨rfl, Option.some.inj (ok_inj hr)⟩
      · simp only [hja, ↓reduceIte] at hr; exact Or.inr ⟨hja, n, hn, hj, hr⟩
    · rintro (⟨rfl, rfl⟩ | ⟨hne, n, hn, hj, hr⟩)
      · obtain ⟨n, hn, ha, _⟩ := hslot; exact ⟨n, hcnt_eq.trans hn, ha, by rw [hrow_eq at_]; simp [row']⟩
      · exact ⟨n, hcnt_eq.trans hn, hj, by rw [hrow_eq j]; simp [hne, hr]⟩
  have hslot_ne_nm : ∀ j rj, j ≠ at_ → SlotSome mem s j rj → slotRecordId j rj ≠ nm := fun j rj hja _ heq =>
    hja (congrArg fictionet_interface_streams.tcp.TcpName.row (tcpNameId_inj heq))
  have hnames_eq : names (toHostLog (l ++ es)) = names (toHostLog l) ++ [nm] := by
    rw [hthl, TcpLayerTopHandshakeHostLog.names_append]; rfl
  have hnames_iff : ∀ n, n ∈ names (toHostLog (l ++ es)) ↔ n ∈ names (toHostLog l) := fun n => by
    rw [hnames_eq, List.mem_append, List.mem_singleton]
    exact ⟨fun h0 => h0.elim id (· ▸ hrm.in_names), Or.inl⟩
  have haw_eq : ∀ n, awaitsAt n (toHostLog (l ++ es)) = awaitsAt n (toHostLog l) := fun n => by
    rw [hthl]
    by_cases hnn : n = nm
    · subst n; rw [awaitsAt_snoc_non_open _ _ x1 rfl]
    · rw [awaitsAt_snoc_ne (Ne.symm hnn)]
  have hrm' : RowMatchesInc (bufLaw laws) (runsLaw laws) (l ++ es) nm row' inc' :=
    { hrm with
      crossing_offers := by rw [hinc'_proto]; exact hrm.crossing_offers
      syn_recv_crossing_offer := by rw [hinc'_proto]; exact hrm.syn_recv_crossing_offer
      in_names := (hnames_iff nm).mpr hrm.in_names
      settings_reads := by
        rw [hinc'_ent]
        exact settingsReads_of_append (by simp [Entry.setting]) rfl hrm.settings_reads
      not_ended := by rw [hinc'_proto]; exact hrm.not_ended
      path_room := by rw [hinc'_proto]; exact hrm.path_room
      not_awaiting_rst := by rw [hinc'_proto]; exact hrm.not_awaiting_rst
      not_pending_abort := by rw [hinc'_proto]; exact hrm.not_pending_abort
      no_abort_call := by rw [hinc'_ent, any_abortCall_snoc_icmp]; exact hrm.no_abort_call
      no_owed_rst := by rw [hinc'_proto]; exact hrm.no_owed_rst
      no_pending_obl := by rw [hinc'_ent]; exact hno'
      sent_le_now := by rw [hinc'_proto]; exact hrm.sent_le_now
      phase_eq := by rw [hinc'_proto]; exact hrm.phase_eq
      listening_eq := by rw [hinc'_ent, listening_snoc_icmp]; exact hrm.listening_eq
      listen_sync := fun hlis => by rw [hlis] at hft; exact False.elim hft
      syn_sent_syns := fun hss => by rw [hinc'_proto]; exact hrm.syn_sent_syns hss
      syn_recv_passive := fun hsr => by rw [hinc'_proto]; exact hrm.syn_recv_passive hsr
      syn_recv_listen_carried := fun hsr hop hftw => by
        have hph_ne : phase inc.agreed (proj (entries inc.log)) ≠ .start := by
          show phase inc.agreed inc.proto ≠ .start
          have hsr0 : row.state = .SynReceived := hsr
          rw [hrm.phase_eq, rowPhase, hsr0]; intro h; cases h
        have hlc_eq : listenCarried inc'.agreed inc'.log = listenCarried inc.agreed inc.log := by
          show listenCarried inc.agreed (inc.carried ++ (inc.own ++ [x1.ev])) = _
          rw [← List.append_assoc]
          exact listenCarried_snoc_icmp_of_ne_start inc.agreed inc.log t ie hph_ne
        dsimp only; rw [hlc_eq, haw_eq]
        exact hrm.syn_recv_listen_carried hsr hop hftw
      agreed_scaling_sync := fun hft0 hns => by rw [hinc'_proto]; exact hrm.agreed_scaling_sync hft0 hns
      agreed_sack_sync := fun hft0 hns htw => by rw [hinc'_proto]; exact hrm.agreed_sack_sync hft0 hns htw
      repair_sack_sync := hrm.repair_sack_sync
      live_sync := fun hft0 => by
        obtain ⟨a1, a2⟩ := hrm.live_sync hft0
        exact ⟨by rw [hinc'_ent, connectionLive_snoc_icmp]; exact a1,
               fun hss => by
                 show HostForm.listens (inc.carried ++ (inc.own ++ [x1.ev])) = false
                 rw [← List.append_assoc]; exact (listens_snoc_icmp _ t ie).trans (a2 hss)⟩
      state_sync := fun hft0 => by rw [hinc'_proto]; exact hrm.state_sync hft0
      fin_called_iff := fun hft0 => by rw [hinc'_ent, any_closeCall_snoc_icmp]; exact hrm.fin_called_iff hft0
      fin_sent_iff := fun hft0 => by rw [hinc'_proto]; exact hrm.fin_sent_iff hft0
      snd_sync := fun hft0 hlt => by rw [hinc'_proto]; exact hrm.snd_sync hft0 hlt
      unsent_syn_no_syns := fun hft0 heq => by rw [hinc'_proto]; exact hrm.unsent_syn_no_syns hft0 heq
      rcv_sync := fun hft0 hns => by rw [hinc'_proto]; exact hrm.rcv_sync hft0 hns
      rx_ack_window_sync := fun hft0 => by rw [hinc'_proto]; exact hrm.rx_ack_window_sync hft0
      early_above_next := fun hft0 => hrm.early_above_next hft0
      rx_urgent_sync := fun hft0 hns hnf => by
        rw [hinc'_proto, hinc'_ent, receivedStream_snoc_icmp]; exact hrm.rx_urgent_sync hft0 hns hnf
      rx_urgent_floor := fun hft0 hns hnf => by
        rw [hinc'_proto, hinc'_ent, receivedStream_snoc_icmp]; exact hrm.rx_urgent_floor hft0 hns hnf
      agreed_sync := fun hft0 hns => by rw [hinc'_proto]; exact hrm.agreed_sync hft0 hns
      our_syns_ws := by rw [hinc'_proto]; exact hrm.our_syns_ws
      ts_sync := fun hft0 hon => by rw [hinc'_proto]; exact hrm.ts_sync hft0 hon
      settings_sync := by
        rw [hinc'_ent]
        have hlc : ∀ {α : Type} (p : UserCall → Option α),
            lastCall (entries inc.log ++ [.icmp t ie]) p = lastCall (entries inc.log) p :=
          fun p => lastCall_snoc_icmp (entries inc.log) t ie p
        simpa [row', nagleOn, cubicOn, r2Now, userTimeoutNow, keepAliveNow, reportsOn, diffservNow,
          ttlNow, openedPassively, hlc] using hrm.settings_sync
      cubic_sync := fun four notTimeWait active => by
        rw [show inc'.agreed = inc.agreed from rfl, hinc'_proto, hinc'_ent, cubicCaBounds_snoc_quiet _ _ (.icmp t ie)
          (fun _ _ eq => by cases eq) (fun _ _ eq => by cases eq) (fun _ eq => by cases eq)]
        exact hrm.cubic_sync four notTimeWait active
      cong_sync := fun hft0 hest => by
        rw [hinc'_proto] at hest
        have previous := hrm.cong_sync hft0 hest
        unfold rowCongestionHistory rowPreviousLoss rowAvoidanceHistory at previous ⊢
        obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14⟩ := previous
        have hrep := rowRepairHistory_append (c' := row') (inc' := inc') [.icmp t ie]
          c14 hinc'_ent rfl (Nat.le_refl _) (Nat.le_refl _) (Or.inl rfl) (Nat.le_refl _) (Nat.le_refl _) id
          (fun j x m hj => by
            match j with
            | 0 => simp at hj
            | _ + 1 => simp at hj)
          (fun j t' cv' pc' hj => by
            match j with
            | 0 => simp at hj
            | _ + 1 => simp at hj)
        refine ⟨by rw [hinc'_ent, congestionNow_snoc_icmp]; exact c1,
          c2, c3,
          by rw [hinc'_ent, dupAcks_snoc_icmp]; exact c4,
          by rw [hinc'_ent, dupAcks_snoc_icmp]; exact c5,
          by rw [hinc'_ent, inRecovery_snoc_icmp, lossEpisode_snoc_icmp]; exact c6,
          by rw [hinc'_ent, inRecovery_snoc_icmp, lossEpisode_snoc_icmp]; exact c7,
          fun ep hep => by
            rw [hinc'_ent, lossEpisode_snoc_icmp] at hep
            obtain ⟨e1, e2, e3, e4, e5, e6, e7⟩ := c8 ep hep
            rw [hinc'_ent]
            exact ⟨e1, e2, e3, e4, e5, round_part_append (es := [Entry.icmp t ie])
              (fun e he s n h => by subst h; simp at he)
              e6 e7 (Nat.le_refl _) rfl rfl (Nat.le_refl _)⟩,
          by rw [hinc'_ent, rtoRecoveryPoint_snoc_icmp]; exact c9,
          by rw [hinc'_proto]; exact c10,
          by rw [hinc'_proto]; exact c11,
          by rw [hinc'_ent, lossEpisode_snoc_icmp]; exact c12,
          fun i0 s0 n0 hi0 hget hss y hy1 hy2 hocc => ?_, hrep⟩
        rw [hinc'_ent] at hi0 hget hss ⊢
        have hi0_lt : i0 < (entries inc.log).length :=
          lt_of_getElem?_snoc_ne hget (by intro h0; cases h0)
        rw [getElem?_snoc_lt hi0_lt] at hget
        rw [take_snoc_le _ _ (by omega)] at hss
        have hres := c13 i0 s0 n0 hi0_lt hget hss y hy1 hy2 hocc
        dsimp only [inc', row'] at hres ⊢
        refine ⟨fun h => Eq.trans ?_ (hres.1 h), fun h => ?_⟩
        · apply sum_range_snoc (entries inc.log) (.icmp t ie) i0 hi0_lt
          · simp [List.getElem?_append_right (Nat.le_refl _)]
          · intro k hk; rw [getElem?_snoc_lt hk, take_snoc_le _ _ (by omega)]
        · rw [maxSmss_snoc_icmp (entries inc.log) t ie i0 hi0_lt]
          refine Nat.le_trans (Nat.le_of_eq ?_) (hres.2 h)
          apply sum_range_snoc (entries inc.log) (.icmp t ie) i0 hi0_lt
          · simp [List.getElem?_append_right (Nat.le_refl _)]
          · intro k hk; rw [getElem?_snoc_lt hk, take_snoc_le _ _ (by omega)]
      ecn_sync := fun hft0 => by
        obtain ⟨e1, e2, e3, e4, e5, e6, e7, e9, e10⟩ := hrm.ecn_sync hft0
        refine ⟨by rw [hinc'_proto]; exact e1, by rw [hinc'_proto]; exact e2,
          by rw [hinc'_proto]; exact e3, by rw [hinc'_proto]; exact e4,
          by rw [hinc'_proto]; exact e5, by rw [hinc'_proto]; exact e6,
          by rw [hinc'_ent, reducedThisWindow_snoc_icmp]; exact e7,
          fun hntw i0 x0 m0 hi0 hact hece hmay hnr c0 hc0 hcle hnt => ?_,
          by
            rw [hinc'_ent, hinc'_proto, TcpLayerTopInv.MarkerCovers,
              TcpLayerTopInv.lro_snoc_other _ _ (.icmp _ _) trivial,
              TcpLayerTopInv.sentNew_snoc_other _ _ (.icmp _ _) (fun _ _ h => by cases h)]
            exact e10⟩
        rw [hinc'_ent] at hi0 hmay hnr hc0 hnt ⊢
        have hi0_lt : i0 < (entries inc.log).length :=
          lt_of_getElem?_snoc_ne hi0 (by intro h0; cases h0)
        rw [getElem?_snoc_lt hi0_lt] at hi0
        rw [take_snoc_le _ _ (by omega)] at hmay hnr hc0
        rw [rtoAtReaction_snoc_icmp _ _ _ _ _ hi0_lt]
        exact e9 hntw i0 x0 m0 hi0 hact hece hmay hnr c0 hc0 hcle
          (fun j hij hj e' he' => hnt j hij (by simp; omega) e' (by rwa [getElem?_snoc_lt hj]))
      owed_sync := fun hft0 => by rw [hinc'_proto]; exact hrm.owed_sync hft0
      syn_ack_peer_sync := fun hft0 hsr huna => by rw [hinc'_proto]; exact hrm.syn_ack_peer_sync hft0 hsr huna
      ecn_setup_syn_ack := fun hft0 hecn huna => by rw [hinc'_proto]; exact hrm.ecn_setup_syn_ack hft0 hecn huna
      urgent_sync := fun hft0 => by
        rw [hinc'_proto, hinc'_ent, urgentEndOffset_snoc_icmp]; exact hrm.urgent_sync hft0
      alive_sync := fun hft0 => by rw [hinc'_proto]; exact hrm.alive_sync hft0
      ack_allowance_sync := fun hft0 hns => by rw [hinc'_proto]; exact hrm.ack_allowance_sync hft0 hns
      retrans_sync := fun hft0 hlt => by
        obtain ⟨hiss_eq, huna_eq, hnxt_eq, -, -⟩ := hrm.snd_sync hft (by have := hf_i.2.1; have h0 : row.send.una.val < row.send.max.val := hlt; omega)
        have hout := outstanding_una_of_snd_sync hiss_eq huna_eq hnxt_eq hlt hf_i.2.2.2.2.2.1
        obtain ⟨r1, r2, r3, r4⟩ := hrm.retrans_sync hft0 hlt
        refine ⟨by rw [hinc'_ent, stalledSince_snoc_icmp _ _ _ _ _ hout]; exact r1,
          r2,
          fun hw0 => by
            rw [hinc'_ent, TcpLayerTopInv.rtoProbeSince_snoc_keep _ _ _ _ (by intro _ _ h; cases h) (by intro _ _ _ h; cases h) (by intro _ _ h; cases h)
              (probeTransmissions_snoc_icmp _ _ _ _ _ hout)]
            exact r3 hw0,
          fun hr1 hron => by
            rw [hinc'_ent] at hron ⊢
            have hron0 : reportsOn tcpEndpointConfig (entries inc.log) = true := by
              unfold reportsOn settingsNow at hron ⊢
              rwa [Settings.read_append] at hron
            obtain ⟨k, tk, hss, hreach, hget⟩ := r4 hr1 hron0
            have hklt : k < (entries inc.log).length := (List.getElem?_eq_some_iff.mp hget).1
            exact ⟨k, tk, sameStall_snoc_icmp _ _ _ _ _ _ hss,
              by rw [take_snoc_le _ _ (by omega)]; exact hreach,
              by rwa [getElem?_snoc_lt hklt]⟩⟩
      rto_sync := fun hft0 => by
        rw [hinc'_ent, rtoAfter_snoc_icmp]; exact hrm.rto_sync hft0
      retrans_timer_ge_lastSend := fun hft0 hne hlt => by
        rw [hinc'_ent, lastSend_snoc_icmp]; exact hrm.retrans_timer_ge_lastSend hft0 hne hlt
      last_send_rto := fun hft0 he y t0 r0 hout hls => by
        rw [hinc'_ent, lastSend_snoc_icmp] at hls
        rw [hinc'_ent, rtoAfter_snoc_icmp]
        rw [hinc'_proto] at he hout
        exact hrm.last_send_rto hft0 he y t0 r0 hout hls
      karn_sync := fun hft0 => by
        obtain ⟨k1, k2⟩ := hrm.karn_sync hft0
        rw [hinc'_ent]
        refine ⟨fun ha => ?_, fun hoff hnf i0 s0 n0 hi0 hget hss honce y hy1 hy2 hocc => ?_⟩
        · obtain ⟨h1, h2, i0, s0, n0, hi0, hget, hs_at, hss, honce, hocc⟩ := k1 ha
          exact ⟨h1, h2, i0, s0, n0, by simp; omega, by rwa [getElem?_snoc_lt hi0], hs_at,
            by rwa [take_snoc_le _ _ (by omega)],
            (sentOnce_snoc_icmp inc.agreed (entries inc.log) t ie hi0 s0).mpr honce, hocc⟩
        · have hi0_lt : i0 < (entries inc.log).length :=
            lt_of_getElem?_snoc_ne hget (by intro h0; cases h0)
          rw [getElem?_snoc_lt hi0_lt] at hget
          rw [take_snoc_le _ _ (by omega)] at hss
          have honce' := (sentOnce_snoc_icmp inc.agreed (entries inc.log) t ie hi0_lt s0).mp honce
          rcases k2 hoff hnf i0 s0 n0 hi0_lt hget hss honce' y hy1 hy2 hocc with
            ⟨k0, tk, rk, hik, hklt, hgetk⟩ | ⟨k0, ek, hik, hklt, hgetk, hm⟩
          · exact Or.inl ⟨k0, tk, rk, hik, by simp; omega, by rwa [getElem?_snoc_lt hklt]⟩
          · refine Or.inr ⟨k0, ek, hik, by simp; omega, by rwa [getElem?_snoc_lt hklt], ?_⟩
            cases ek with
            | lossDetected _ _ | timerExpired _ => exact hm
            | sent z m =>
              rw [take_snoc_le _ _ (by omega)]; exact hm
            | _ => exact hm
      sent_before := fun hft0 => by rw [hinc'_proto]; exact hrm.sent_before hft0
      written_eq := fun hft0 => by rw [hinc'_ent, written_snoc_icmp, sentNew_snoc_icmp]; exact hrm.written_eq hft0
      send_buf_bytes := fun hft0 => by rw [hinc'_ent, sendStream_snoc_icmp]; exact hrm.send_buf_bytes hft0
      recv_buf_bytes := fun hft0 hns => by rw [hinc'_ent, hinc'_proto, receivedStream_snoc_icmp]; exact hrm.recv_buf_bytes hft0 hns
      recv_early_bytes := fun hft0 hns => by rw [hinc'_proto]; exact hrm.recv_early_bytes hft0 hns }
  have hsub_ne : ∀ n, n ≠ nm → subLog n (toHostLog (l ++ es)) = subLog n (toHostLog l) := fun n hne => by
    rw [hthl, TcpLayerTopHandshakeHostLog.subLog_append]; simp [subLog, Ne.symm hne]
  have hrm_other : ∀ n r0 c0, n ≠ nm → RowMatchesInc (bufLaw laws) (runsLaw laws) l n r0 c0 →
      RowMatchesInc (bufLaw laws) (runsLaw laws) (l ++ es) n r0 c0 := fun n r0 c0 hne hm =>
    { hm with
      in_names := (hnames_iff n).mpr hm.in_names
      listen_sync := fun hl =>
        let ⟨a1, a2, a3, a4, a5, a6⟩ := hm.listen_sync hl
        ⟨a1, a2, a3, by rw [haw_eq]; exact a4, a5, by rw [hsub_ne n hne]; exact a6⟩
      syn_recv_listen_carried := fun received passive restored => by
        rw [haw_eq]
        exact hm.syn_recv_listen_carried received passive restored }
  have hrm_other_back : ∀ n r0 c0, n ≠ nm → RowMatchesInc (bufLaw laws) (runsLaw laws) (l ++ es) n r0 c0 →
      RowMatchesInc (bufLaw laws) (runsLaw laws) l n r0 c0 := fun n r0 c0 hne hm =>
    { hm with
      in_names := (hnames_iff n).mp hm.in_names
      listen_sync := fun hl =>
        let ⟨a1, a2, a3, a4, a5, a6⟩ := hm.listen_sync hl
        ⟨a1, a2, a3, by rw [haw_eq] at a4; exact a4, a5, by rw [hsub_ne n hne] at a6; exact a6⟩
      syn_recv_listen_carried := fun received passive restored => by
        have carried := hm.syn_recv_listen_carried received passive restored
        rw [haw_eq] at carried
        exact carried }
  have hClk' : ClockInv mem laws config.receive_bytes key s' (l ++ es) :=
    { key_eq := hf_k.trans hRel.clock_inv.key_eq, non_decreasing := hnd',
      clock_eq := by rw [hf_clk, hlat_eq, ht_eq_eff],
      host_time_le := fun e0 he0 ta hta => by
        rw [hf_clk]
        rw [hthl, List.mem_append, List.mem_singleton] at he0
        rcases he0 with hm | rfl
        · exact Nat.le_trans (hRel.clock_inv.host_time_le e0 hm ta hta) hclk_le
        · simp only [x1, HostEv.time, Ev.time, Entry.time, Option.some.injEq] at hta; rw [← hta, ht_eq_eff]
      owed_cap_pos := by rw [hf_o]; exact hRel.clock_inv.owed_cap_pos
      owed_cap_ok := by rw [hf_o]; exact hRel.clock_inv.owed_cap_ok
      owed_len_le := by rw [hf_o, hf_ol]; exact hRel.clock_inv.owed_len_le
      owed_start_lt := by rw [hf_o, hf_os]; exact hRel.clock_inv.owed_start_lt
      turn_bound := fun n hn hp => by rw [hf_t]; exact hRel.clock_inv.turn_bound n (hcnt_eq.symm.trans hn) hp
      deferred_clock := fun hne => by
        rw [hf_da, hf_clk]; exact Nat.le_trans (hRel.clock_inv.deferred_clock (by rwa [← hf_dm])) hclk_le
      row_now_le := fun j rj hsj => by
        rw [hf_clk]
        rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
        · exact Nat.le_trans (hRel.clock_inv.row_now_le at_ row hslot) hclk_le
        · exact Nat.le_trans (hRel.clock_inv.row_now_le j rj hsj) hclk_le
      row_ecn_hold_clock := fun j rj hsj => by
        rw [hf_clk]
        rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
        · exact (hRel.clock_inv.row_ecn_hold_clock at_ row hslot).of_frame rfl id rfl hclk_le
        · exact (hRel.clock_inv.row_ecn_hold_clock j rj hsj).clock_mono hclk_le }
  have hQ' : HostQueueInv mem laws s' (l ++ es) :=
    { owed_match := by
        rw [howed_eq]
        obtain ⟨ost, h1, h2, h3, h4, h5, h6⟩ := hRel.host_queue.owed_match
        refine ⟨ost, h1, by rw [hf_ol]; exact h2,
          fun k hk => by rw [hf_o, hf_os]; exact h3 k (by rwa [← hf_ol]), h4, ?_, ?_⟩
        · intro n entry hmem
          obtain ⟨j, rj, ends0, sq, tos, hop, tsp, tsv, tse, hsj, hid, hrst, hm⟩ := h5 n entry hmem
          by_cases hja : j = at_
          · subst j; obtain ⟨_, _, _, hr1⟩ := hslot; obtain ⟨_, _, _, hr2⟩ := hsj
            rw [hr1] at hr2; obtain rfl := Option.some.inj (ok_inj hr2)
            exact ⟨at_, row', ends0, sq, tos, hop, tsp, tsv, tse, (hslot_cases at_ row').mpr (Or.inl ⟨rfl, rfl⟩), hid, hrst, hm⟩
          · exact ⟨j, rj, ends0, sq, tos, hop, tsp, tsv, tse, (hslot_cases j rj).mpr (Or.inr ⟨hja, hsj⟩), hid, hrst, hm⟩
        · intro j rj ends0 sq tos hop tsp tsv tse hsj hrst
          rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
          · exact h6 at_ row ends0 sq tos hop tsp tsv tse hslot hrst
          · exact h6 j rj ends0 sq tos hop tsp tsv tse hsj hrst
      deferred_rows_sync := fun ⟨j, rj, hsj, hst, hcd⟩ => by
        rw [hf_dm]
        rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
        · exact hRel.host_queue.deferred_rows_sync ⟨at_, row, hslot, hst, hcd⟩
        · exact hRel.host_queue.deferred_rows_sync ⟨j, rj, hsj, hst, hcd⟩
      deferred_row_logged := fun j rj hsj hne hcd => by
        rw [hf_da]
        rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
        · exact List.mem_append_left _ (hRel.host_queue.deferred_row_logged at_ row hslot hne hcd)
        · exact List.mem_append_left _ (hRel.host_queue.deferred_row_logged j rj hsj hne hcd)
      deferred_owed_imp := fun hne => by rw [hf_ol]; exact hRel.host_queue.deferred_owed_imp (by rwa [← hf_dm])
      deferred_mask_bits := by rw [hf_dm]; exact hRel.host_queue.deferred_mask_bits
      deferred_at_far := fun hz => by rw [hf_da]; exact hRel.host_queue.deferred_at_far (by rwa [← hf_dm])
      reports_owed_sound := fun hf j rj hsj => by
        have hf0 := hrep_owed_imp hf
        rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
        · exact hRel.host_queue.reports_owed_sound hf0 at_ row hslot
        · exact hRel.host_queue.reports_owed_sound hf0 j rj hsj
      advice_owed_sound := fun hf j rj hsj => by
        rw [hf_ao] at hf
        rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
        · exact hRel.host_queue.advice_owed_sound hf at_ row hslot
        · exact hRel.host_queue.advice_owed_sound hf j rj hsj
      pending_reports_match := by
        rw [hrep_eq]
        refine ⟨prs, hprs_eq, hprs_nd, ?_, ?_⟩
        · intro j rj hsj
          rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
          · exact hprs_pend at_ row hslot
          · exact hprs_pend j rj hsj
        · intro n r0; rw [hprs_mem n r0]; constructor
          · rintro ⟨j, rj, hsj, hid, hrp⟩
            by_cases hja : j = at_
            · subst j
              obtain ⟨_, _, _, hr1⟩ := hslot; obtain ⟨_, _, _, hr2⟩ := hsj
              rw [hr1] at hr2; obtain rfl := Option.some.inj (ok_inj hr2)
              exact ⟨at_, row', (hslot_cases at_ row').mpr (Or.inl ⟨rfl, rfl⟩), hid, hrp⟩
            · exact ⟨j, rj, (hslot_cases j rj).mpr (Or.inr ⟨hja, hsj⟩), hid, hrp⟩
          · rintro ⟨j, rj, hsj, hid, hrp⟩
            rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
            · exact ⟨at_, row, hslot, hid, hrp⟩
            · exact ⟨j, rj, hsj, hid, hrp⟩ }
  have hact_cases : ∀ j rj c0, ActiveRowInc mem laws s' cs' (l ++ es) j rj c0 →
      (at_ = j ∧ row' = rj ∧ inc' = c0) ∨ (j ≠ at_ ∧ ActiveRowInc mem laws s cs l j rj c0) := by
    rintro j rj c0 ⟨hsj, hne, hlast, hm0⟩
    rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨hja, hsj⟩
    · simp only [cs', show slotRecordId at_ row' = nm from rfl, ↓reduceIte] at hlast
      rw [List.getLast?_append_of_ne_nil _ (by simp), List.getLast?_singleton, Option.some.injEq] at hlast
      exact Or.inl ⟨rfl, rfl, hlast⟩
    · have hne_id := hslot_ne_nm j rj hja hsj
      simp only [cs', hne_id, ↓reduceIte] at hlast
      exact Or.inr ⟨hja, hsj, hne, hlast, hrm_other_back _ _ _ hne_id hm0⟩
  have hlistenClean : ∀ n ∈ names (toHostLog (l ++ es)), ∀ c0 ∈ cs' n,
      nextStart c0.toConn = .listen → proj (entries (startPrefix c0.agreed c0.log)) = [] := by
    intro n named c0 member next
    have oldNamed := (hnames_iff n).mp named
    by_cases same : n = nm
    · subst n
      simp only [cs', ↓reduceIte, List.mem_append, List.mem_singleton] at member
      rcases member with previous | rfl
      · exact hrows.listen_start_clean nm oldNamed c0
          (by rw [hcs_nm]; exact List.mem_append_left _ previous) next
      · have nextSame : nextStart inc'.toConn = nextStart inc.toConn := by
          unfold nextStart
          rw [show inc'.toConn.proto = inc.toConn.proto from hinc'_proto]
        rw [Uniq.startPrefix_proj_protoRel (a₁ := inc'.agreed) (a₂ := inc.agreed)
          (l₁ := inc'.log) (l₂ := inc.log) (Or.inl hinc'_proto)]
        exact hrows.listen_start_clean nm oldNamed inc hinc_mem (nextSame ▸ next)
    · simp only [cs', same, ↓reduceIte] at member
      exact hrows.listen_start_clean n oldNamed c0 member next
  have hRows' : RowsInv mem laws config key s' cs' (l ++ es) :=
    { count_ok := by obtain ⟨n, h1, h2⟩ := hrows.count_ok; exact ⟨n, hcnt_eq.trans h1, h2⟩
      listen_start_clean := hlistenClean
      gen_mono := fun j rj g hsj hmem => by
        rw [hnames_iff] at hmem
        rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
        · exact hrows.gen_mono at_ row g hslot hmem
        · exact hrows.gen_mono j rj g hsj hmem
      cold_mask_sound := fun j rj hsj => by
        rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
        · exact hrows.cold_mask_sound at_ row hslot
        · exact hrows.cold_mask_sound j rj hsj
      live_no_reset := fun j rj hsj hne => by
        rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
        · exact hrows.live_no_reset at_ row hslot hne
        · exact hrows.live_no_reset j rj hsj hne
      live_no_close_report := fun j rj hsj hne => by
        rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
        · exact hrows.live_no_close_report at_ row hslot hne
        · exact hrows.live_no_close_report j rj hsj hne
      est_fin_none := fun j rj hsj => by
        rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
        · exact hrows.est_fin_none at_ row hslot
        · exact hrows.est_fin_none j rj hsj
      est_recv_fin := fun j rj hsj => by
        rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
        · exact hrows.est_recv_fin at_ row hslot
        · exact hrows.est_recv_fin j rj hsj
      rx_shift_eq := fun j rj hsj => by
        rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
        · exact hrows.rx_shift_eq at_ row hslot
        · exact hrows.rx_shift_eq j rj hsj
      retrans_limits_wf := fun j rj hsj => by
        rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
        · exact hrows.retrans_limits_wf at_ row hslot
        · exact hrows.retrans_limits_wf j rj hsj
      syn_una_iss_sync := fun j rj hsj hft0 => by
        rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
        · exact hrows.syn_una_iss_sync at_ row hslot hft0
        · exact hrows.syn_una_iss_sync j rj hsj hft0
      ts_offset_sync := fun j rj hsj hft0 => by
        rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
        · exact hrows.ts_offset_sync at_ row hslot hft0
        · exact hrows.ts_offset_sync j rj hsj hft0
      receive_shift_sync := fun j rj hsj hft0 => by
        rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
        · exact hrows.receive_shift_sync at_ row hslot hft0
        · exact hrows.receive_shift_sync j rj hsj hft0
      pre_sync_clean := fun j rj hsj => by
        rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
        · exact hrows.pre_sync_clean at_ row hslot
        · exact hrows.pre_sync_clean j rj hsj
      send_max_le_buf := fun j rj hsj hft0 => by
        rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
        · exact hrows.send_max_le_buf at_ row hslot hft0
        · exact hrows.send_max_le_buf j rj hsj hft0
      reopen_no_syn_data := fun n hn c0 hc0 y m hcar => by
        rw [hnames_iff] at hn
        by_cases hnn : n = nm
        · subst n; simp only [cs', ↓reduceIte, List.mem_append, List.mem_singleton] at hc0
          rcases hc0 with hi | rfl
          · exact hrows.reopen_no_syn_data nm hn c0 (by rw [hcs_nm]; exact List.mem_append_left _ hi) y m hcar
          · exact hrows.reopen_no_syn_data nm hn inc hinc_mem y m hcar
        · simp only [cs', hnn, ↓reduceIte] at hc0
          exact hrows.reopen_no_syn_data n hn c0 hc0 y m hcar
      all_syns_ws := fun n hn c0 hc0 hnc => by
        rw [hnames_iff] at hn
        by_cases hnn : n = nm
        · subst n; simp only [cs', ↓reduceIte, List.mem_append, List.mem_singleton] at hc0
          rcases hc0 with hi | rfl
          · exact hrows.all_syns_ws nm hn c0 (by rw [hcs_nm]; exact List.mem_append_left _ hi) hnc
          · rw [hinc'_proto] at hnc ⊢; exact hrows.all_syns_ws nm hn inc hinc_mem hnc
        · simp only [cs', hnn, ↓reduceIte] at hc0
          exact hrows.all_syns_ws n hn c0 hc0 hnc
      slot_wf := fun j rj hsj => by
        rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨hja, hsj⟩
        · refine ⟨hwf_i.1, hwf_i.2.1, hwf_i.2.2.1, hwf_i.2.2.2.1, hwf_i.2.2.2.2.1, hwf_i.2.2.2.2.2.1,
            hwf_i.2.2.2.2.2.2.1, hwf_i.2.2.2.2.2.2.2.1, hwf_i.2.2.2.2.2.2.2.2.1, hwf_i.2.2.2.2.2.2.2.2.2.1,
            hwf_i.2.2.2.2.2.2.2.2.2.2.1, hwf_i.2.2.2.2.2.2.2.2.2.2.2.1, hwf_i.2.2.2.2.2.2.2.2.2.2.2.2.1,
            fun hcl => absurd hcl hne_cl,
            fun hl => by rw [hl] at hft; exact False.elim hft,
            fun _ => by
              obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17,
                f18, f19, f20, f21, f22, f23, f24, f25, f26, f27, f28, f29, _⟩ := hf_i
              exact ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17,
                f18, f19, f20, f21, f22, f23, f24, f25, f26, f27, f28, f29,
                inc', by simp [cs', show slotRecordId at_ row' = nm from rfl], hrm', hgen_pos⟩⟩
        · have hwf := hrows.slot_wf j rj hsj
          have hne_id := hslot_ne_nm j rj hja hsj
          refine ⟨hwf.1, hwf.2.1, hwf.2.2.1, hwf.2.2.2.1, hwf.2.2.2.2.1, hwf.2.2.2.2.2.1,
            hwf.2.2.2.2.2.2.1, hwf.2.2.2.2.2.2.2.1, hwf.2.2.2.2.2.2.2.2.1, hwf.2.2.2.2.2.2.2.2.2.1,
            hwf.2.2.2.2.2.2.2.2.2.2.1, hwf.2.2.2.2.2.2.2.2.2.2.2.1, hwf.2.2.2.2.2.2.2.2.2.2.2.2.1,
            hwf.2.2.2.2.2.2.2.2.2.2.2.2.2.1, ?_, ?_⟩
          · intro hl; obtain ⟨hw, c0, hgl, hm, hgp⟩ := hwf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hl
            exact ⟨hw, c0, by simp [cs', hne_id, hgl], hrm_other _ _ _ hne_id hm, hgp⟩
          · intro hft0
            obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17,
              f18, f19, f20, f21, f22, f23, f24, f25, f26, f27, f28, f29, c0, hgl, hm, hgp⟩ :=
              hwf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hft0
            exact ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17,
              f18, f19, f20, f21, f22, f23, f24, f25, f26, f27, f28, f29,
              c0, by simp [cs', hne_id, hgl], hrm_other _ _ _ hne_id hm, hgp⟩
      closed_inc_ended := fun n hn c0 hc0 hnot_own => by
        rw [hnames_iff] at hn
        have hc0_old : c0 ∈ cs n := by
          by_cases hnn : n = nm
          · subst n; simp only [cs', ↓reduceIte, List.mem_append, List.mem_singleton] at hc0
            rcases hc0 with hi | rfl
            · rw [hcs_nm]; exact List.mem_append_left _ hi
            · exact False.elim (hnot_own ⟨at_, row', (hslot_cases at_ row').mpr (Or.inl ⟨rfl, rfl⟩), hne_cl, rfl, hrm'⟩)
          · simp only [cs', hnn, ↓reduceIte] at hc0; exact hc0
        have hnot_own_old : ¬ ActiveRowOwns mem laws s l n c0 := by
          rintro ⟨j, rj, hsj, hne_j, hid, hm_j⟩
          by_cases hja : j = at_
          · subst j; obtain ⟨_, _, _, hr1⟩ := hslot; obtain ⟨_, _, _, hr2⟩ := hsj
            rw [hr1] at hr2; obtain rfl := Option.some.inj (ok_inj hr2)
            subst hid
            simp only [cs', show slotRecordId at_ row = nm from rfl, ↓reduceIte, List.mem_append, List.mem_singleton] at hc0
            rcases hc0 with hi | rfl
            · have hlink := hrec_nm.2.1; rw [hcs_nm, List.map_append, List.map_singleton] at hlink
              have hend_init : ∀ (bef : Option (Conn Msg)) (xs0 : List (Conn Msg)) (z : Conn Msg),
                  Linked bef (xs0 ++ [z]) → ∀ a ∈ xs0, ended a.proto = true := by
                intro bef xs0 z hl
                induction xs0 generalizing bef with
                | nil => intro _ ha; cases ha
                | cons u us ih =>
                  cases us with
                  | nil => simp only [List.cons_append, List.nil_append, Linked] at hl; intro a ha; rw [List.mem_singleton] at ha; subst ha; exact hl.1.1
                  | cons v vs => simp only [List.cons_append, Linked] at hl; intro a ha; rcases List.mem_cons.mp ha with rfl | hr; exact hl.1.1; exact ih (some u) hl.2 a hr
              have he := hend_init none (init.map Inc.toConn) inc.toConn hlink c0.toConn (List.mem_map.mpr ⟨c0, hi, rfl⟩)
              exact absurd he (by simp [Inc.toConn, hm_j.not_ended])
            · exact hnot_own ⟨at_, row', (hslot_cases at_ row').mpr (Or.inl ⟨rfl, rfl⟩), hne_cl, rfl, hrm'⟩
          · exact hnot_own ⟨j, rj, (hslot_cases j rj).mpr (Or.inr ⟨hja, hsj⟩), hne_j, hid,
              hrm_other _ _ _ (hid ▸ hslot_ne_nm j rj hja hsj) hm_j⟩
        obtain ⟨hend, hrest, hack⟩ := hrows.closed_inc_ended n hn c0 hc0_old hnot_own_old
        refine ⟨hend, hrest, fun hrec' => ?_⟩
        rw [hlat_eq] at hrec'
        have hht' : ∀ e0 ∈ toHostLog (l ++ es), ∀ ta, e0.time = some ta → ta ≤ t := fun e0 he0 ta hta => by
          have := hClk'.host_time_le e0 he0 ta hta; rwa [hf_clk, ← ht_eq_eff] at this
        have hack' := Uniq.ackDeadlinesOkCalls_of_recoverable hreads' hht' hrec' ((hnames_iff n).mpr hn)
          (fun c1 hc1 y m hcar => by
            by_cases hnn : n = nm
            · subst n; simp only [cs', ↓reduceIte, List.mem_append, List.mem_singleton] at hc1
              rcases hc1 with hi | rfl
              · exact hrows.reopen_no_syn_data nm hn c1 (by rw [hcs_nm]; exact List.mem_append_left _ hi) y m hcar
              · exact hrows.reopen_no_syn_data nm hn inc hinc_mem y m hcar
            · simp only [cs', hnn, ↓reduceIte] at hc1; exact hrows.reopen_no_syn_data n hn c1 hc1 y m hcar)
          (hlistenClean n ((hnames_iff n).mpr hn)) hc0
          (fun hnc => by
            by_cases hnn : n = nm
            · subst n; simp only [cs', ↓reduceIte, List.mem_append, List.mem_singleton] at hc0
              rcases hc0 with hi | rfl
              · exact hrows.all_syns_ws nm hn c0 (by rw [hcs_nm]; exact List.mem_append_left _ hi) hnc
              · rw [hinc'_proto] at hnc ⊢; exact hrows.all_syns_ws nm hn inc hinc_mem hnc
            · simp only [cs', hnn, ↓reduceIte] at hc0; exact hrows.all_syns_ws n hn c0 hc0 hnc)
        obtain ⟨net0, _, htr0, _⟩ := hrest
        exact ⟨hack', finishedAckOkCalls_of_ended_of_ackDeadlinesOkCalls htr0.2.2.2.2.1 hend hack'⟩
      unique_tcb := fun i1 i2 r1 r2 hne hs1 hs2 hft1 hft2 => by
        rcases (hslot_cases i1 r1).mp hs1 with ⟨rfl, rfl⟩ | ⟨_, hs1⟩
        · rcases (hslot_cases i2 r2).mp hs2 with ⟨rfl, rfl⟩ | ⟨_, hs2⟩
          · exact absurd rfl hne
          · exact hrows.unique_tcb at_ i2 row r2 hne hslot hs2 hft1 hft2
        · rcases (hslot_cases i2 r2).mp hs2 with ⟨rfl, rfl⟩ | ⟨_, hs2⟩
          · exact hrows.unique_tcb i1 at_ r1 row hne hs1 hslot hft1 hft2
          · exact hrows.unique_tcb i1 i2 r1 r2 hne hs1 hs2 hft1 hft2
      unique_listen := fun i1 i2 r1 r2 hne hs1 hs2 hl1 hl2 hp => by
        rcases (hslot_cases i1 r1).mp hs1 with ⟨rfl, rfl⟩ | ⟨_, hs1⟩
        · rw [hl1] at hft; exact False.elim hft
        · rcases (hslot_cases i2 r2).mp hs2 with ⟨rfl, rfl⟩ | ⟨_, hs2⟩
          · rw [hl2] at hft; exact False.elim hft
          · exact hrows.unique_listen i1 i2 r1 r2 hne hs1 hs2 hl1 hl2 hp
      reopen_saved_sync := fun j rj c0 ha hftw => by
        rcases hact_cases j rj c0 ha with ⟨rfl, rfl, rfl⟩ | ⟨hja, ha0⟩
        · obtain ⟨state, reopened, sv, pre, prev, saved, hcs_eq, body, bodySeat⟩ :=
            hrows.reopen_saved_sync at_ row inc ⟨hslot, hne_cl, hinc_last, hrm⟩ hftw
          have hinit_eq : init = pre ++ [prev] := by
            have h1 : init ++ [inc] = (pre ++ [prev]) ++ [inc] := by
              rw [← hcs_nm, hcs_eq]; simp [List.append_assoc]
            exact List.append_cancel_right h1
          refine ⟨state, reopened, sv, pre, prev, saved, ?_, ?_, by reopen_seat bodySeat⟩
          · simp [cs', show slotRecordId at_ row' = nm from rfl, hinit_eq, List.append_assoc]
          · change TcpLayerTopTimersTickSlot.ReopenBody config key inc' prev sv row.settings
              row.reopen.prev_max row.ends ((bufLaw laws).view row.recv_buffer.storage).length
              row.now.val
            unfold TcpLayerTopTimersTickSlot.ReopenBody at body ⊢
            rw [show inc'.pair = inc.pair from rfl, hinc'_ent]
            have foldSame : ∀ initial : Settings,
                Settings.read initial (entries inc.log ++ [.icmp t ie]) =
                  Settings.read initial (entries inc.log) := by
              intro initial
              rw [Settings.read_append]
              rfl
            have observers :
                nagleOn tcpEndpointConfig (entries inc.log ++ [.icmp t ie]) =
                    nagleOn tcpEndpointConfig (entries inc.log) ∧
                cubicOn (entries inc.log ++ [.icmp t ie]) =
                    cubicOn (entries inc.log) ∧
                r2Now tcpEndpointConfig (entries inc.log ++ [.icmp t ie]) =
                    r2Now tcpEndpointConfig (entries inc.log) ∧
                userTimeoutNow (entries inc.log ++ [.icmp t ie]) =
                    userTimeoutNow (entries inc.log) ∧
                keepAliveNow tcpEndpointConfig (entries inc.log ++ [.icmp t ie]) =
                    keepAliveNow tcpEndpointConfig (entries inc.log) ∧
                reportsOn tcpEndpointConfig (entries inc.log ++ [.icmp t ie]) =
                    reportsOn tcpEndpointConfig (entries inc.log) ∧
                diffservNow tcpEndpointConfig (entries inc.log ++ [.icmp t ie]) =
                    diffservNow tcpEndpointConfig (entries inc.log) ∧
                ttlNow tcpEndpointConfig (entries inc.log ++ [.icmp t ie]) =
                    ttlNow tcpEndpointConfig (entries inc.log) := by
              simp only [nagleOn, cubicOn, r2Now, userTimeoutNow, keepAliveNow, reportsOn,
                diffservNow, ttlNow, settingsNow, foldSame, lastCall_snoc_icmp, and_self]
            obtain ⟨nagle, cubic, r2, ut, ka, reports, diffserv, ttl⟩ := observers
            rw [nagle, cubic, r2, ut, ka, reports, diffserv, ttl]
            exact body
        · obtain ⟨state, reopened, sv, pre, prev, saved, hcs_eq, body, bodySeat⟩ :=
            hrows.reopen_saved_sync j rj c0 ha0 hftw
          exact ⟨state, reopened, sv, pre, prev, saved,
            by simp [cs', hslot_ne_nm j rj hja ha0.1, hcs_eq], body, bodySeat⟩ }
  have hNb' : NotBeforeInv mem laws s' cs' (l ++ es) :=
    { rto_floor := fun j rj c0 ha hne => by
        rcases hact_cases j rj c0 ha with ⟨rfl, rfl, rfl⟩ | ⟨-, ha0⟩
        · exact hnb.rto_floor at_ row inc ⟨hslot, hne_cl, hinc_last, hrm⟩ hne
        · exact hnb.rto_floor j rj c0 ha0 hne
      persist_floor := fun j rj c0 ha hne => by
        rcases hact_cases j rj c0 ha with ⟨rfl, rfl, rfl⟩ | ⟨-, ha0⟩
        · exact hnb.persist_floor at_ row inc ⟨hslot, hne_cl, hinc_last, hrm⟩ hne
        · exact hnb.persist_floor j rj c0 ha0 hne
      persist_at_una := fun j rj c0 ha => by
        rcases hact_cases j rj c0 ha with ⟨rfl, rfl, rfl⟩ | ⟨-, ha0⟩
        · exact (hnb.persist_at_una at_ row inc ⟨hslot, hne_cl, hinc_last, hrm⟩).clock_mono
            (by rw [hf_clk]; exact hclk_le)
        · exact (hnb.persist_at_una j rj c0 ha0).clock_mono (by rw [hf_clk]; exact hclk_le)
      time_wait_exact := fun j rj c0 ha htw => by
        rcases hact_cases j rj c0 ha with ⟨rfl, rfl, rfl⟩ | ⟨-, ha0⟩
        · rw [hinc'_proto]; exact hnb.time_wait_exact at_ row inc ⟨hslot, hne_cl, hinc_last, hrm⟩ htw
        · exact hnb.time_wait_exact j rj c0 ha0 htw
      time_wait_only := fun j rj hsj hntw => by
        rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
        · exact hnb.time_wait_only at_ row hslot hntw
        · exact hnb.time_wait_only j rj hsj hntw
      user_timeout_valid := fun j rj hsj hne => by
        rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
        · exact hnb.user_timeout_valid at_ row hslot hne
        · exact hnb.user_timeout_valid j rj hsj hne
      idle_positive_and_eligible := fun j rj hsj hne => by
        rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
        · exact hnb.idle_positive_and_eligible at_ row hslot hne
        · exact hnb.idle_positive_and_eligible j rj hsj hne
      idle_deadlines_exact := fun j rj hsj => by
        rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
        · exact hnb.idle_deadlines_exact at_ row hslot
        · exact hnb.idle_deadlines_exact j rj hsj
      rtt_min_floor := fun j rj hsj => by
        rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
        · exact hnb.rtt_min_floor at_ row hslot
        · exact hnb.rtt_min_floor j rj hsj
      timers_wake_eq := fun j rj hsj => by
        rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
        · exact hnb.timers_wake_eq at_ row hslot
        · exact hnb.timers_wake_eq j rj hsj }
  have hDue' : DueInv mem laws s' cs' (l ++ es) :=
    { owed_conn_replies := fun j rj c0 ha hne => by
        rcases hact_cases j rj c0 ha with ⟨rfl, rfl, rfl⟩ | ⟨-, ha0⟩
        · rw [hinc'_proto] at hne; exact hdue.owed_conn_replies at_ row inc ⟨hslot, hne_cl, hinc_last, hrm⟩ hne
        · exact hdue.owed_conn_replies j rj c0 ha0 hne
      active_open_syn_due := fun j rj c0 ha hss hnx => by
        rw [hf_clk]
        rcases hact_cases j rj c0 ha with ⟨rfl, rfl, rfl⟩ | ⟨-, ha0⟩
        · exact (hdue.active_open_syn_due at_ row inc ⟨hslot, hne_cl, hinc_last, hrm⟩ hss hnx).imp id
            (fun h => ⟨h.1, h.2.imp id (fun hfar => hfar.trans (Nat.add_le_add_right hclk_le _))⟩)
        · exact (hdue.active_open_syn_due j rj c0 ha0 hss hnx).imp id
            (fun h => ⟨h.1, h.2.imp id (fun hfar => hfar.trans (Nat.add_le_add_right hclk_le _))⟩)
      ack_deadline_armed := fun j rj c0 idx rx ha hidx hna hno => by
        rcases hact_cases j rj c0 ha with ⟨rfl, rfl, rfl⟩ | ⟨-, ha0⟩
        · rw [hinc'_proto] at hidx hna hno
          obtain ⟨a1, a2, a3, hdisj⟩ := hdue.ack_deadline_armed at_ row inc idx rx ⟨hslot, hne_cl, hinc_last, hrm⟩ hidx hna hno
          refine ⟨a1, a2, a3, ?_⟩
          rcases hdisj with d1 | ⟨d2a, d2b, hdef⟩ | d3
          · exact Or.inl d1
          · exact Or.inr (Or.inl ⟨d2a, d2b, hdef.imp ackDeferredBelow_append_right (fun hle => by rw [hf_clk]; omega)⟩)
          · exact Or.inr (Or.inr d3)
        · obtain ⟨a1, a2, a3, hdisj⟩ := hdue.ack_deadline_armed j rj c0 idx rx ha0 hidx hna hno
          refine ⟨a1, a2, a3, ?_⟩
          rcases hdisj with d1 | ⟨d2a, d2b, hdef⟩ | d3
          · exact Or.inl d1
          · exact Or.inr (Or.inl ⟨d2a, d2b, hdef.imp ackDeferredBelow_append_right (fun hle => by rw [hf_clk]; omega)⟩)
          · exact Or.inr (Or.inr d3)
      unacked_rto_armed := fun j rj c0 t0 ha heo => by
        rw [hf_clk]
        rcases hact_cases j rj c0 ha with ⟨rfl, rfl, rfl⟩ | ⟨-, ha0⟩
        · rw [hinc'_proto] at heo
          obtain ⟨hlt, hdisj⟩ := hdue.unacked_rto_armed at_ row inc t0 ⟨hslot, hne_cl, hinc_last, hrm⟩ heo
          dsimp only [row']
          exact ⟨hlt, hdisj.imp id (fun h2 => h2.imp id (fun hfar => hfar.clock_mono hclk_le))⟩
        · obtain ⟨hlt, hdisj⟩ := hdue.unacked_rto_armed j rj c0 t0 ha0 heo
          exact ⟨hlt, hdisj.imp id (fun h2 => h2.imp id (fun hfar => hfar.clock_mono hclk_le))⟩
      unacked_retransmit_armed := fun j rj c0 ha hlt => by
        rw [hf_clk]
        rcases hact_cases j rj c0 ha with ⟨rfl, rfl, rfl⟩ | ⟨-, ha0⟩
        · have h0 := hdue.unacked_retransmit_armed at_ row inc ⟨hslot, hne_cl, hinc_last, hrm⟩ hlt
          dsimp only [row']
          exact h0.imp id (fun h => h.imp (fun hfar => hfar.clock_mono hclk_le) id)
        · exact (hdue.unacked_retransmit_armed j rj c0 ha0 hlt).imp id
            (fun h => h.imp (fun hfar => hfar.clock_mono hclk_le) id)
      zwp_armed := fun j rj c0 b ha hpw hlen => by
        rw [hf_clk]
        rcases hact_cases j rj c0 ha with ⟨rfl, rfl, rfl⟩ | ⟨-, ha0⟩
        · rw [hinc'_proto] at hpw
          obtain ⟨h1, h2⟩ := hdue.zwp_armed at_ row inc b ⟨hslot, hne_cl, hinc_last, hrm⟩ hpw hlen
          dsimp only [row']
          exact ⟨fun heq => (h1 heq).imp id (fun h => h.imp id (fun hz3 => hz3.imp id (fun hfar => hfar.clock_mono hclk_le))),
                 fun hlt => (h2 hlt).imp id (fun h => h.imp id (fun hfar => hfar.clock_mono hclk_le))⟩
        · obtain ⟨h1, h2⟩ := hdue.zwp_armed j rj c0 b ha0 hpw hlen
          exact ⟨fun heq => (h1 heq).imp id (fun h => h.imp id (fun hz3 => hz3.imp id (fun hfar => hfar.clock_mono hclk_le))),
                 fun hlt => (h2 hlt).imp id (fun h => h.imp id (fun hfar => hfar.clock_mono hclk_le))⟩
      fin_queued_progress := fun j rj c0 ha hq => by
        rw [hf_clk]
        rcases hact_cases j rj c0 ha with ⟨rfl, rfl, rfl⟩ | ⟨-, ha0⟩
        · rcases hdue.fin_queued_progress at_ row inc ⟨hslot, hne_cl, hinc_last, hrm⟩ hq with d1 | d2 | d3 | d4
          · exact Or.inl d1
          · exact Or.inr (Or.inl d2)
          · exact Or.inr (Or.inr (Or.inl d3))
          · exact Or.inr (Or.inr (Or.inr (d4.trans (Nat.add_le_add_right hclk_le _))))
        · rcases hdue.fin_queued_progress j rj c0 ha0 hq with d1 | d2 | d3 | d4
          · exact Or.inl d1
          · exact Or.inr (Or.inl d2)
          · exact Or.inr (Or.inr (Or.inl d3))
          · exact Or.inr (Or.inr (Or.inr (by omega)))
      fin_queued_ready := fun j rj c0 ha queued acknowledged empty hfree => by
        rcases hact_cases j rj c0 ha with ⟨rfl, rfl, rfl⟩ | ⟨-, ha0⟩
        · exact hdue.fin_queued_ready at_ row inc ⟨hslot, hne_cl, hinc_last, hrm⟩ queued acknowledged empty hfree
        · exact hdue.fin_queued_ready j rj c0 ha0 queued acknowledged empty hfree
      unsent_progress := fun j rj c0 ha hft0 hns hlen huna => by
        rw [hf_clk]
        rcases hact_cases j rj c0 ha with ⟨rfl, rfl, rfl⟩ | ⟨-, ha0⟩
        · rcases hdue.unsent_progress at_ row inc ⟨hslot, hne_cl, hinc_last, hrm⟩ hft0 hns hlen huna with d1 | d2 | d3
          · exact Or.inl d1
          · exact Or.inr (Or.inl d2)
          · exact Or.inr (Or.inr (d3.trans (Nat.add_le_add_right hclk_le _)))
        · rcases hdue.unsent_progress j rj c0 ha0 hft0 hns hlen huna with d1 | d2 | d3
          · exact Or.inl d1
          · exact Or.inr (Or.inl d2)
          · exact Or.inr (Or.inr (by omega))
      pending_reset_tracked := fun j rj hsj hnr => by
        rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
        · exact hdue.pending_reset_tracked at_ row hslot hnr
        · exact hdue.pending_reset_tracked j rj hsj hnr
      pending_report_pullable := fun j rj c0 ha hnp => by
        rcases hact_cases j rj c0 ha with ⟨rfl, rfl, rfl⟩ | ⟨-, ha0⟩
        · exact absurd (show NoPendingEndpointObligations tcpEndpointConfig inc'.agreed (entries inc'.log)
              inc'.start.isReopened by rw [hinc'_ent]; exact hno') hnp
        · obtain ⟨hp1, hp2⟩ := hdue.pending_report_pullable j rj c0 ha0 hnp
          exact ⟨hp1, hrep_owed_true hp2⟩ }
  have hRel' : TcpTopRel mem laws config key s' (l ++ es) (h ++ xs) :=
    { kept := hKept', clock_inv := hClk', host_queue := hQ',
      witness := ⟨cs', hreads', hRows', hNb', hDue'⟩
      no_wire_close := by
        rw [hthl]
        exact hRel.no_wire_close.append (NoWireClose.conn (by intro _ equal; cases equal))
      open_first := by
        rw [hthl]
        exact hRel.open_first.append (NoActiveOpen.conn (by intro _ _ _ _ equal; cases equal)) }
  have hAt : r.At t es := fun e0 he0 ta hta => by
    simp only [es, List.mem_singleton] at he0
    subst he0
    (simp only [r, Rfc.time, tcpHostForm, HostCalls.form, ev1, x1,
      CallsEv.time, HostEv.time, Ev.time, Entry.time, Option.some.injEq] at hta; exact hta.symm)
  have hOT : OnTime r l es t t := by
    intro hrec
    obtain ⟨hack_l, hfin_l, hlive_l⟩ :=
      ackDeadlines_and_live_of_rel_recoverable hRel.clock_inv hreads hrows (by rw [ht_eq_eff]; exact hclk_le) hrec
    refine recoverable_of_rel_at hClk' hQ' hreads' hRows' (by rw [hf_clk, ht_eq_eff])
      ?_ ?_ ?_ hKept'.allowed.2.2.2.2.1
    · intro n hn c0 hc0
      rw [hnames_iff] at hn
      by_cases hnn : n = nm
      · subst n; simp only [cs', ↓reduceIte, List.mem_append, List.mem_singleton] at hc0
        rcases hc0 with hi | rfl
        · exact ackDeadlinesOkCalls_append_right (hack_l nm hn c0 (by rw [hcs_nm]; exact List.mem_append_left _ hi))
        · rw [hinc'_proto]; exact ackDeadlinesOkCalls_append_right (hack_l nm hn inc hinc_mem)
      · simp only [cs', hnn, ↓reduceIte] at hc0
        exact ackDeadlinesOkCalls_append_right (hack_l n hn c0 hc0)
    · intro n hn c0 hc0 hna'
      have hend := (hRows'.closed_inc_ended n hn c0 hc0 hna').1
      rw [hnames_iff] at hn
      have hc0_old : c0 ∈ cs n := by
        by_cases hnn : n = nm
        · subst n; simp only [cs', ↓reduceIte, List.mem_append, List.mem_singleton] at hc0
          rcases hc0 with hi | rfl
          · rw [hcs_nm]; exact List.mem_append_left _ hi
          · rw [hinc'_proto, hrm.not_ended] at hend; cases hend
        · simp only [cs', hnn, ↓reduceIte] at hc0; exact hc0
      have hna_old : ¬ ActiveRowOwns mem laws s l n c0 := by
        rintro ⟨_, _, _, _, _, hm⟩; rw [hm.not_ended] at hend; cases hend
      exact finishedAckOkCalls_append_right (hfin_l n hn c0 hc0_old hna_old)
    · intro j rj c0 ha idx rx hidx hna
      rcases hact_cases j rj c0 ha with ⟨rfl, rfl, rfl⟩ | ⟨-, ha0⟩
      · rw [hinc'_proto] at hidx hna
        rcases hlive_l at_ row inc ⟨hslot, hne_cl, hinc_last, hrm⟩ idx rx hidx hna with
          ⟨k, tx, hik, hk, htm, hacks⟩ | hlt | hdb
        · exact Or.inl ⟨k, tx, hik, by rwa [hinc'_proto], htm.imp id ackDeferredBelow_append_right, by rwa [hinc'_proto]⟩
        · exact Or.inr (Or.inl hlt)
        · exact Or.inr (Or.inr (ackDeferredBelow_append_right hdb))
      · rcases hlive_l j rj c0 ha0 idx rx hidx hna with ⟨k, tx, hik, hk, htm, hacks⟩ | hlt | hdb
        · exact Or.inl ⟨k, tx, hik, hk, htm.imp id ackDeferredBelow_append_right, hacks⟩
        · exact Or.inr (Or.inl hlt)
        · exact Or.inr (Or.inr (ackDeferredBelow_append_right hdb))
  have hStep : TcpLayerTopRowsInvPlus.RecordsStep mem laws config key s cs s' (l ++ es) := by
    refine ⟨cs', hreads', hRows', hNb', hDue', fun hrec => ?_⟩
    intro j rj hsj
    rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨hja, hsj⟩
    · have old := hrec at_ row hslot
      rw [hcs_nm] at old
      simp only [cs', show slotRecordId at_ row' = nm from rfl, ↓reduceIte]
      exact TcpLayerTopRowsInvPlus.LastRecords.snoc
        (rowRecords_of_icmp_note ch se row.reports old.snoc_last rfl (Or.inl ⟨t, ie, rfl⟩) rfl
          hinc'_ent (fun _ _ h => nomatch h))
        (old.saved.of_snoc (TcpLayerTopRowsInvPlus.ReopenKept.of_same rfl rfl))
    · have hne_id := hslot_ne_nm j rj hja hsj
      simp only [cs', hne_id, ↓reduceIte]
      exact hrec j rj hsj
  exact TcpLayerTopRowsInvPlus.arriveOblRecords_of_done harr hRel' hStep hAt hOT

/-! ## Case 4: Matched ICMP with `settings.reports = .On` (`[.host (.conn nm .icmp), .queueReport]`) -/

theorem arrive_icmp_report_on {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s s' : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now eff : U64) (p : U8) (e : fictionet_interface_datagrams.Errored (Slice U8))
    (at_ : Usize) (row : conn.Conn Bf Rn) (msg : fictionet_interface_datagrams.IcmpMessage)
    (v6 : Bool) (quoted_seq pos : U32 × U64)
    (hRel : TcpTopRel mem laws config key s l h)
    {cs : Nat → List (Inc Msg)}
    (hreads : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hrows : RowsInv mem laws config key s cs l)
    (hnb : NotBeforeInv mem laws s cs l) (hdue : DueInv mem laws s cs l)
    (heff : eff.val = max s.clock.val now.val)
    (harr : (tcpTakes mem).arrive s now (.Upward (.Error p e)) = ok (.Done, s'))
    (hslot : SlotSome mem s at_ row)
    (hft : HasFourTuple row.state)
    (_hnsyn : row.state = .SynSent → row.send.max ≠ row.send.iss)
    (hproto6 : (tcpErroredOf e).protocol = 6)
    (hqpair : icmpQuotedPair (tcpErroredOf e) = some (endsToPair row.ends))
    (hqseq : (tcpErroredOf e).quotedSeq = some (UInt32.ofNat quoted_seq.1.val))
    (hv6_eq : v6 = (tcpErroredOf e).ipv6)
    (hkind_eq : msg.kind.val = (tcpErroredOf e).type)
    (hcode_eq : msg.code.val = (tcpErroredOf e).code)
    {said : icmp.Reading}
    (reading : icmp.reading msg v6 = ok said)
    (ordinary : ∀ mtu, said ≠ .TooBig mtu)
    (hnq : !(!v6 && msg.kind.val == 4) = true)
    (hlift : seq.lift_seq row.send.una quoted_seq.1 = ok quoted_seq.2)
    (huna_le : row.send.una.val ≤ quoted_seq.2.val)
    (hpos_lt : quoted_seq.2.val < row.send.max.val)
    (hrow' :
      s'.owed = s.owed ∧ s'.owed_start = s.owed_start ∧ s'.owed_len = s.owed_len ∧
      s'.key = s.key ∧ s'.turn = s.turn ∧ s'.prepared = s.prepared ∧ s'.built = s.built ∧
      s'.reports_owed = true ∧ s'.advice_owed = s.advice_owed ∧
      s'.deferred_mask = s.deferred_mask ∧
      s'.deferred_at = s.deferred_at ∧ s'.clock = eff ∧
      mem.fictionet_corelayerRowsSelf_RowsConnInst.count s'.rows =
        mem.fictionet_corelayerRowsSelf_RowsConnInst.count s.rows ∧
      ∀ j, mem.fictionet_corelayerRowsSelf_RowsConnInst.row s'.rows j =
        if j = at_ then ok (some
          { row with
            changed := true, incarnation.soft_error := some msg,
            reports := { row.reports with
              icmp := { active := true, ipv6 := v6, kind := msg.kind, code := msg.code },
              pending := true } })
        else mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows j) :
    TcpLayerTopRowsInvPlus.ArriveOblRecords mem laws config key s cs l h now (.Upward (.Error p e)) := by
  let _ := pos
  let row' : conn.Conn Bf Rn :=
    { row with
      changed := true, incarnation.soft_error := some msg,
      reports := { row.reports with
        icmp := { active := true, ipv6 := v6, kind := msg.kind, code := msg.code },
        pending := true } }
  obtain ⟨hf_o, hf_os, hf_ol, hf_k, hf_t, hf_p, hf_b, hf_ro, hf_ao, hf_dm, hf_da, hf_clk, hcnt_eq, hrow_eq⟩ := hrow'
  let r := tcpHostForm config.receive_bytes key
  let t := r.clock l now
  let ie : IcmpError Msg := tcpErroredOf e
  let rep : Report := .icmp ie.ipv6 ie.type ie.code
  let nm : Nat := slotRecordId at_ row
  let xs : List LayerEv := [.below (.Upward (.Error p e))]
  have hclk_le : s.clock.val ≤ eff.val := by rw [heff]; exact Nat.le_max_left _ _
  have ht_eq_eff : t = eff.val := by rw [heff, hRel.clock_inv.clock_eq]; exact Nat.max_comm _ _
  have hle_lat : r.latest l ≤ t := Nat.le_max_right now.val (r.latest l)
  have hwf_i := hrows.slot_wf at_ row hslot
  have hf_i := hwf_i.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hft
  obtain ⟨inc, hinc_last, hrm, hgen_pos⟩ := hf_i.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hne_cl : row.state ≠ .Closed := by intro hcl; rw [hcl] at hft; exact hft
  have hcs_split : ∃ init, cs nm = init ++ [inc] := by
    cases hcs : cs nm with
    | nil => rw [hcs] at hinc_last; cases hinc_last
    | cons a rest =>
      rw [hcs] at hinc_last
      have hne : a :: rest ≠ [] := by simp
      have hgl : (a :: rest).getLast hne = inc := by
        rw [List.getLast?_eq_getLast_of_ne_nil hne] at hinc_last; exact Option.some.inj hinc_last
      exact ⟨(a :: rest).dropLast, by rw [← hgl, List.dropLast_append_getLast hne]⟩
  obtain ⟨init, hcs_nm⟩ := hcs_split
  let x1 : Tagged Msg := ⟨some inc.pair, none, .entry (.icmp t ie)⟩
  let x2 : Tagged Msg := ⟨none, none, .entry (.report t rep)⟩
  let ev1 : CallsEv Msg := .host (.conn nm x1)
  let ev2 : CallsEv Msg := .queueReport nm t rep
  let es : List (CallsEv Msg) := [ev1, ev2]
  let inc' : Inc Msg := { inc with own := inc.own ++ [x1.ev, x2.ev] }
  let cs' : Nat → List (Inc Msg) := fun n => if n = nm then init ++ [inc'] else cs n
  have hthl : toHostLog (l ++ es) = toHostLog l ++ [.conn nm x1, .conn nm x2] := by
    rw [toHostLog_append]; rfl
  have hinc'_ent : entries inc'.log = entries inc.log ++ [.icmp t ie, .report t rep] := by
    show entries (inc.carried ++ (inc.own ++ [.entry (.icmp t ie), .entry (.report t rep)])) = _
    rw [← List.append_assoc, entries_append2_icmp_report]; rfl
  have hinc'_proto : inc'.proto = inc.proto := by
    show proj (entries inc'.log) = proj (entries inc.log)
    rw [hinc'_ent, proj_append2_icmp_report]
  have hinc_mem : inc ∈ cs nm := by rw [hcs_nm]; simp
  have hrec_nm := hreads.1 nm hrm.in_names
  obtain ⟨net, hnet, hev_ok, htrace⟩ := hrec_nm.2.2.2.2.2.2.2.2 inc hinc_mem
  have hht_le : ∀ a ∈ toHostLog l, ∀ ta, a.time = some ta → ta ≤ t := fun a ha ta hta =>
    Nat.le_trans (hRel.clock_inv.host_time_le a ha ta hta) (by rw [ht_eq_eff]; exact hclk_le)
  have hent_le : ∀ x ∈ entries inc.log, x.time ≤ t :=
    inc_entries_time_le hreads hrm.in_names hinc_mem hht_le
  have hnq_ie : ie.sourceQuench = false := by
    unfold IcmpError.sourceQuench
    rw [← hv6_eq, ← hkind_eq]
    cases hv6 : v6 <;> simp [hv6] at hnq ⊢
    exact hnq
  have hiss_lt_max : row.send.iss.val < row.send.max.val := by
    have := hf_i.2.1; omega
  obtain ⟨hiss_eq, huna_eq, hnxt_eq, -, -⟩ := hrm.snd_sync hft hiss_lt_max
  have hcyc : seq.CYCLE.val = 4294967296 := by simp [seq.CYCLE]
  have hlim : seq.LIMIT.val = 4611686018427387904 := by simp [seq.LIMIT]
  have hinf : ie.seqInFlight inc.agreed inc.proto = true :=
    seqInFlight_of_lift_seq (by rw [hiss_eq]; rfl) huna_eq hnxt_eq hqseq
      (by have := hf_i.1; have := hf_i.2.1; omega)
      (by have := hf_i.2.2.1; have := hf_i.2.2.2.1; have := hf_i.2.2.2.2.1; omega)
      hf_i.2.2.2.2.2.1 hlift huna_le hpos_lt
  have pmtu : IcmpPathMtuOk (tcpLocalConfigOf config.receive_bytes key) inc.agreed
      (entries inc.log ++ [.icmp t ie, .report t rep]) := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      _, _, _, _, _, _, _, ⟨_, oldPmtu⟩, _⟩ := htrace
    exact icmpPathMtuOk_append_from_non_mtu_reading oldPmtu t ie [.report t rep]
      msg v6 reading ordinary hv6_eq hkind_eq hcode_eq
      (by intro i ti err; cases i <;> simp) (by intro ti limit; simp)
  obtain ⟨htrace', hno'⟩ := endpointTraceUntimed_and_noPending_snoc_icmp_report
    (tcpLocalConfigOf config.receive_bytes) key net 0 tcpEndpointConfig
    inc.agreed (entries inc.log) inc.start.isReopened t ie htrace hrm.no_pending_obl hent_le hnq_ie hinf pmtu
  have hinc'_ok : inc'.Ok (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig := by
    refine ⟨net, hnet, fun z hz => ?_, by rw [hinc'_ent]; exact htrace'⟩
    rw [List.mem_append, List.mem_cons, List.mem_singleton] at hz
    rcases hz with h0 | rfl | rfl
    · exact hev_ok z h0
    · trivial
    · trivial
  have hreop' : IncReopens (tcpLocalConfigOf config.receive_bytes) key 0 (init ++ [inc']) := by
    have h0 := hrec_nm.2.2.2.1; rw [hcs_nm] at h0
    exact incReopens_append2_same_proto init inc x1.ev x2.ev hinc'_proto h0
  have hpair_eq : endsToPair row.ends = inc.pair := hrm.pair_eq hft
  have hrec_tcb : recordAt cs (toHostLog l) nm = ⟨[inc.pair], []⟩ := by
    rw [← hpair_eq]; exact recordAt_tcb hreads hrows hslot hft
  have hev1 : EvOk cs (toHostLog l) (.conn nm x1) := by
    refine ⟨inc.pair, hproto6, by rw [← hpair_eq]; exact hqpair, ?_, fun _ hq => Option.some.inj hq.symm⟩
    unfold Holds; rw [hrec_tcb]
  have htot : (subLog nm (toHostLog l)).length = totalOwn (init ++ [inc]) := by
    have hfl := congrArg List.length hrec_nm.2.2.2.2.2.1; rw [hcs_nm] at hfl; simpa [totalOwn] using hfl
  have hstate_same : ∀ d, (d = 1 ∨ d = 2) →
      stateOf (init ++ [inc']) ((subLog nm (toHostLog l)).length + d) (awaitsAt nm (toHostLog l)) =
        recordAt cs (toHostLog l) nm := by
    intro d hd
    unfold recordAt stateOf
    rw [hcs_nm]
    have hge_init : totalOwn init ≤ (subLog nm (toHostLog l)).length := by rw [htot, totalOwn_append]; omega
    rw [current_append_right init [inc'] (by simp) (by omega),
        current_append_right init [inc] (by simp) hge_init]
    have hsub : (subLog nm (toHostLog l)).length - totalOwn init = inc.own.length := by
      rw [htot, totalOwn_append, totalOwn_cons, totalOwn_nil]; omega
    have hsub_d : (subLog nm (toHostLog l)).length + d - totalOwn init = inc.own.length + d := by omega
    simp only [current, hsub, hsub_d, inc', List.take_length]
    rcases hd with rfl | rfl
    · have htk : (inc.own ++ [x1.ev, x2.ev]).take (inc.own.length + 1) = inc.own ++ [x1.ev] := by
        rw [List.take_append]; simp
      rw [htk]
      have hp1 : proj (entries (inc.carried ++ (inc.own ++ [x1.ev]))) = proj (entries (inc.carried ++ inc.own)) := by
        rw [← List.append_assoc, TcpLayerTopRecoverable.entries_append]
        simp [entries, proj, x1, Entry.event?]
      have hl1 : HostForm.listens (inc.carried ++ (inc.own ++ [x1.ev])) = HostForm.listens (inc.carried ++ inc.own) := by
        unfold HostForm.listens
        rw [← List.append_assoc, TcpLayerTopRecoverable.entries_append]
        simp [entries, x1, lastCall]
      have ha1 : HostForm.activeOpen (inc.carried ++ (inc.own ++ [x1.ev])) = HostForm.activeOpen (inc.carried ++ inc.own) := by
        unfold HostForm.activeOpen
        rw [← List.append_assoc, TcpLayerTopRecoverable.entries_append]
        simp [entries, x1, lastCall]
      simp [hp1, hl1, ha1]
    · have htk : (inc.own ++ [x1.ev, x2.ev]).take (inc.own.length + 2) = inc.own ++ [x1.ev, x2.ev] :=
        List.take_of_length_le (by simp)
      rw [htk]
      have hl2 : HostForm.listens (inc.carried ++ (inc.own ++ [x1.ev, x2.ev])) = HostForm.listens (inc.carried ++ inc.own) := by
        rw [← List.append_assoc]; exact listens_append2_icmp_report _ t ie rep
      have ha2 : HostForm.activeOpen (inc.carried ++ (inc.own ++ [x1.ev, x2.ev])) = HostForm.activeOpen (inc.carried ++ inc.own) := by
        unfold HostForm.activeOpen
        rw [← List.append_assoc, TcpLayerTopRecoverable.entries_append]
        simp [entries, x1, x2, lastCall]
      have hp2 : proj (entries (inc.carried ++ (inc.own ++ [x1.ev, x2.ev]))) = proj (entries (inc.carried ++ inc.own)) := hinc'_proto
      simp [hp2, hl2, ha2]
  have hreads' : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig
      (toHostLog (l ++ es)) cs' := by
    rw [hthl]
    exact hostReads_append2_existing_conn hreads nm x1 x2 init inc hrm.in_names hcs_nm
      (fun hend => by rw [hinc'_proto, hrm.not_ended] at hend; cases hend)
      hreop'
      (by unfold TagOk Fits; refine ⟨fun _ hq => Option.some.inj hq.symm, fun _ => rfl,
            fun _ _ _ h => by simp [x1, Ev.ends] at h, by simp [x1, OpensOk, Ev.openCall]⟩)
      (by unfold TagOk Fits; refine ⟨fun _ h => by simp [x2] at h, fun h => by simp [x2, Ev.addressed] at h,
            fun _ _ _ h => by simp [x2, Ev.ends] at h, by simp [x2, OpensOk, Ev.openCall]⟩)
      hinc'_ok hev1 (fun _ _ => trivial) rfl rfl
      (fun a ha ta tb hta htb => by
        simp only [x1, Ev.time, Entry.time, Option.some.injEq] at htb; subst htb; exact hht_le a ha ta hta)
      (fun a ha ta tb hta htb => by
        simp only [x2, Ev.time, Entry.time, Option.some.injEq] at htb; subst htb; exact hht_le a ha ta hta)
      (fun t1 t2 ht1 ht2 => by
        simp only [x1, x2, Ev.time, Entry.time, Option.some.injEq] at ht1 ht2; omega)
      (fun nm' p' hne hp => by
        rw [hstate_same 1 (Or.inl rfl)] at hp
        have hu := hreads.2.2.2.1 (toHostLog l).length nm nm' p' (Ne.symm hne)
        simpa using hu (by simpa using hp))
      (fun nm' p' hne hp => by
        rw [hstate_same 2 (Or.inr rfl)] at hp
        have hu := hreads.2.2.2.1 (toHostLog l).length nm nm' p' (Ne.symm hne)
        simpa using hu (by simpa using hp))
  have hlat_eq : r.latest (l ++ es) = t := latest_append_const l es now (by simp [es]) (by
    intro e0 he0; simp only [es, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at he0
    rcases he0 with rfl | rfl <;> rfl)
  have hnd' : NonDecreasing (l ++ es) := nonDecreasing_append2 hRel.clock_inv.non_decreasing rfl rfl hle_lat
  have howed_eq : owedState (l ++ es) = owedState l := by
    unfold owedState; rw [owedFrom_append]
    cases owedFrom OwedState.empty l <;> rfl
  obtain ⟨prs, hprs_eq, hprs_nd, hprs_pend, hprs_mem⟩ := hRel.host_queue.pending_reports_match
  let prs' := upsertReport prs nm rep
  have hprs'_eq : pendingReports (l ++ es) = some prs' := by
    unfold pendingReports at hprs_eq ⊢
    rw [pendingReportsFrom_append, hprs_eq]
    rfl
  have hKept' : Kept r tcpReading (l ++ es) (h ++ xs) := by
    refine ⟨⟨⟨cs', hreads'⟩, by rw [howed_eq]; exact hRel.kept.allowed.2.1,
      ⟨prs', hprs'_eq⟩, hnd',
      unmatchedIcmpOk_append hRel.kept.allowed.2.2.2.2.1 (by simp [es, ev1, ev2]),
      hostChallengeThrottleOk_without_host_limit rfl⟩, ?_, ?_, ?_, ?_⟩
    · rw [List.flatMap_append, hRel.kept.below, tookBelow_append, List.nil_append]
      simp [r, tcpHostForm, HostCalls.form, es, ev1, ev2, x1, xs, ie, CallsEv.below, HostEv.below,
        Tagged.below, TcpProtoSpec.Ev.below, hostBelowToCalls, tookBelow, tcpReading]
    · rw [List.flatMap_append, hRel.kept.above, tookAbove_append, List.nil_append]
      simp [r, tcpHostForm, HostCalls.form, es, ev1, ev2, x1, xs, CallsEv.above, HostEv.above,
        Tagged.above, TcpProtoSpec.Ev.above, tookAbove]
    · change List.Forall₂ tcpReading.up (ups (h ++ xs)) ((l ++ es).flatMap CallsEv.up)
      rw [ups_append, List.flatMap_append]
      exact forall₂_append hRel.kept.up (by
        simp [es, ev1, ev2, x1, xs, ups, Calls.Ev.asUp, CallsEv.up, HostEv.up, Tagged.up,
          TcpProtoSpec.Ev.up, TcpProtoSpec.Ev.isOpen])
    · change List.Forall₂ tcpReading.down (downs (h ++ xs)) ((l ++ es).flatMap CallsEv.down)
      rw [downs_append, List.flatMap_append]
      exact forall₂_append hRel.kept.down (by
        simp [es, ev1, ev2, x1, xs, downs, Calls.Ev.asDown, CallsEv.down, HostEv.down, Tagged.down,
          TcpProtoSpec.Ev.down])
  have hslot_cases : ∀ j rj, SlotSome mem s' j rj ↔
      (at_ = j ∧ row' = rj) ∨ (j ≠ at_ ∧ SlotSome mem s j rj) := by
    intro j rj; constructor
    · rintro ⟨n, hn, hj, hr⟩
      rw [hcnt_eq] at hn; rw [hrow_eq j] at hr
      by_cases hja : j = at_
      · subst j; simp only [↓reduceIte] at hr; exact Or.inl ⟨rfl, Option.some.inj (ok_inj hr)⟩
      · simp only [hja, ↓reduceIte] at hr; exact Or.inr ⟨hja, n, hn, hj, hr⟩
    · rintro (⟨rfl, rfl⟩ | ⟨hne, n, hn, hj, hr⟩)
      · obtain ⟨n, hn, ha, _⟩ := hslot; exact ⟨n, hcnt_eq.trans hn, ha, by rw [hrow_eq at_]; simp [row']⟩
      · exact ⟨n, hcnt_eq.trans hn, hj, by rw [hrow_eq j]; simp [hne, hr]⟩
  have hslot_ne_nm : ∀ j rj, j ≠ at_ → SlotSome mem s j rj → slotRecordId j rj ≠ nm := fun j rj hja _ heq =>
    hja (congrArg fictionet_interface_streams.tcp.TcpName.row (tcpNameId_inj heq))
  have hnames_eq : names (toHostLog (l ++ es)) = names (toHostLog l) ++ [nm, nm] := by
    rw [hthl, TcpLayerTopHandshakeHostLog.names_append]; rfl
  have hnames_iff : ∀ n, n ∈ names (toHostLog (l ++ es)) ↔ n ∈ names (toHostLog l) := fun n => by
    rw [hnames_eq, List.mem_append, List.mem_cons, List.mem_singleton]
    exact ⟨fun h0 => h0.elim id (fun h1 => h1.elim (· ▸ hrm.in_names) (· ▸ hrm.in_names)), Or.inl⟩
  have haw_eq : ∀ n, awaitsAt n (toHostLog (l ++ es)) = awaitsAt n (toHostLog l) := fun n => by
    have hsp : toHostLog l ++ [HostEv.conn nm x1, HostEv.conn nm x2] =
        (toHostLog l ++ [HostEv.conn nm x1]) ++ [HostEv.conn nm x2] := by simp
    rw [hthl, hsp]
    by_cases hnn : n = nm
    · subst n; rw [awaitsAt_snoc_non_open _ _ x2 rfl, awaitsAt_snoc_non_open _ _ x1 rfl]
    · rw [awaitsAt_snoc_ne (Ne.symm hnn), awaitsAt_snoc_ne (Ne.symm hnn)]
  have hrm' : RowMatchesInc (bufLaw laws) (runsLaw laws) (l ++ es) nm row' inc' :=
    { hrm with
      crossing_offers := by rw [hinc'_proto]; exact hrm.crossing_offers
      syn_recv_crossing_offer := by rw [hinc'_proto]; exact hrm.syn_recv_crossing_offer
      in_names := (hnames_iff nm).mpr hrm.in_names
      settings_reads := by
        rw [hinc'_ent]
        exact settingsReads_of_append (by simp [Entry.setting]) rfl hrm.settings_reads
      not_ended := by rw [hinc'_proto]; exact hrm.not_ended
      path_room := by rw [hinc'_proto]; exact hrm.path_room
      not_awaiting_rst := by rw [hinc'_proto]; exact hrm.not_awaiting_rst
      not_pending_abort := by rw [hinc'_proto]; exact hrm.not_pending_abort
      no_abort_call := by rw [hinc'_ent, any_abortCall_append2_icmp_report]; exact hrm.no_abort_call
      no_owed_rst := by rw [hinc'_proto]; exact hrm.no_owed_rst
      no_pending_obl := by rw [hinc'_ent]; exact hno'
      sent_le_now := by rw [hinc'_proto]; exact hrm.sent_le_now
      phase_eq := by rw [hinc'_proto]; exact hrm.phase_eq
      listening_eq := by rw [hinc'_ent, listening_append2_icmp_report]; exact hrm.listening_eq
      listen_sync := fun hlis => by rw [hlis] at hft; exact False.elim hft
      syn_sent_syns := fun hss => by rw [hinc'_proto]; exact hrm.syn_sent_syns hss
      syn_recv_passive := fun hsr => by rw [hinc'_proto]; exact hrm.syn_recv_passive hsr
      syn_recv_listen_carried := fun hsr hop hftw => by
        have hph_ne : phase inc.agreed (proj (entries inc.log)) ≠ .start := by
          show phase inc.agreed inc.proto ≠ .start
          have hsr0 : row.state = .SynReceived := hsr
          rw [hrm.phase_eq, rowPhase, hsr0]; intro h; cases h
        have hlc_eq : listenCarried inc'.agreed inc'.log = listenCarried inc.agreed inc.log := by
          show listenCarried inc.agreed (inc.carried ++ (inc.own ++ [x1.ev, x2.ev])) = _
          rw [← List.append_assoc]
          exact listenCarried_append2_icmp_report_of_ne_start inc.agreed inc.log t ie rep hph_ne
        dsimp only; rw [hlc_eq, haw_eq]
        exact hrm.syn_recv_listen_carried hsr hop hftw
      agreed_scaling_sync := fun hft0 hns => by rw [hinc'_proto]; exact hrm.agreed_scaling_sync hft0 hns
      agreed_sack_sync := fun hft0 hns htw => by rw [hinc'_proto]; exact hrm.agreed_sack_sync hft0 hns htw
      repair_sack_sync := hrm.repair_sack_sync
      live_sync := fun hft0 => by
        obtain ⟨a1, a2⟩ := hrm.live_sync hft0
        exact ⟨by rw [hinc'_ent, connectionLive_append2_icmp_report]; exact a1,
               fun hss => by
                 show HostForm.listens (inc.carried ++ (inc.own ++ [x1.ev, x2.ev])) = false
                 rw [← List.append_assoc]; exact (listens_append2_icmp_report _ t ie rep).trans (a2 hss)⟩
      state_sync := fun hft0 => by rw [hinc'_proto]; exact hrm.state_sync hft0
      fin_called_iff := fun hft0 => by rw [hinc'_ent, any_closeCall_append2_icmp_report]; exact hrm.fin_called_iff hft0
      fin_sent_iff := fun hft0 => by rw [hinc'_proto]; exact hrm.fin_sent_iff hft0
      snd_sync := fun hft0 hlt => by rw [hinc'_proto]; exact hrm.snd_sync hft0 hlt
      unsent_syn_no_syns := fun hft0 heq => by rw [hinc'_proto]; exact hrm.unsent_syn_no_syns hft0 heq
      rcv_sync := fun hft0 hns => by rw [hinc'_proto]; exact hrm.rcv_sync hft0 hns
      rx_ack_window_sync := fun hft0 => by rw [hinc'_proto]; exact hrm.rx_ack_window_sync hft0
      early_above_next := fun hft0 => hrm.early_above_next hft0
      rx_urgent_sync := fun hft0 hns hnf => by
        rw [hinc'_proto, hinc'_ent, receivedStream_append2_icmp_report]; exact hrm.rx_urgent_sync hft0 hns hnf
      rx_urgent_floor := fun hft0 hns hnf => by
        rw [hinc'_proto, hinc'_ent, receivedStream_append2_icmp_report]; exact hrm.rx_urgent_floor hft0 hns hnf
      agreed_sync := fun hft0 hns => by rw [hinc'_proto]; exact hrm.agreed_sync hft0 hns
      our_syns_ws := by rw [hinc'_proto]; exact hrm.our_syns_ws
      ts_sync := fun hft0 hon => by rw [hinc'_proto]; exact hrm.ts_sync hft0 hon
      settings_sync := by
        rw [hinc'_ent]
        have hlc : ∀ {α : Type} (p : UserCall → Option α),
            lastCall (entries inc.log ++ [.icmp t ie, .report t rep]) p = lastCall (entries inc.log) p :=
          fun p => lastCall_append2_icmp_report (entries inc.log) t ie rep p
        simpa [row', nagleOn, cubicOn, r2Now, userTimeoutNow, keepAliveNow, reportsOn, diffservNow,
          ttlNow, openedPassively, hlc] using hrm.settings_sync
      cubic_sync := fun four notTimeWait active => by
        rw [show inc'.agreed = inc.agreed from rfl, hinc'_proto, hinc'_ent]
        rw [show entries inc.log ++ [Entry.icmp t ie, Entry.report t rep] =
          (entries inc.log ++ [Entry.icmp t ie]) ++ [Entry.report t rep] from
          (List.append_assoc (entries inc.log) [Entry.icmp t ie] [Entry.report t rep]).symm]
        rw [cubicCaBounds_snoc_quiet _ _ (.report t rep)
          (fun _ _ eq => by cases eq) (fun _ _ eq => by cases eq) (fun _ eq => by cases eq)]
        rw [cubicCaBounds_snoc_quiet _ _ (.icmp t ie)
          (fun _ _ eq => by cases eq) (fun _ _ eq => by cases eq) (fun _ eq => by cases eq)]
        exact hrm.cubic_sync four notTimeWait active
      cong_sync := fun hft0 hest => by
        rw [hinc'_proto] at hest
        have previous := hrm.cong_sync hft0 hest
        unfold rowCongestionHistory rowPreviousLoss rowAvoidanceHistory at previous ⊢
        obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14⟩ := previous
        have hrep := rowRepairHistory_append (c' := row') (inc' := inc') [.icmp t ie, .report t rep]
          c14 hinc'_ent rfl (Nat.le_refl _) (Nat.le_refl _) (Or.inl rfl) (Nat.le_refl _) (Nat.le_refl _) id
          (fun j x m hj => by
            match j with
            | 0 => simp at hj
            | 1 => simp at hj
            | _ + 2 => simp at hj)
          (fun j t' cv' pc' hj => by
            match j with
            | 0 => simp at hj
            | 1 => simp at hj
            | _ + 2 => simp at hj)
        refine ⟨by rw [hinc'_ent, congestionNow_append2_icmp_report]; exact c1,
          c2, c3,
          by rw [hinc'_ent, dupAcks_append2_icmp_report]; exact c4,
          by rw [hinc'_ent, dupAcks_append2_icmp_report]; exact c5,
          by rw [hinc'_ent, inRecovery_append2_icmp_report, lossEpisode_append2_icmp_report]; exact c6,
          by rw [hinc'_ent, inRecovery_append2_icmp_report, lossEpisode_append2_icmp_report]; exact c7,
          fun ep hep => by
            rw [hinc'_ent, lossEpisode_append2_icmp_report] at hep
            obtain ⟨e1, e2, e3, e4, e5, e6, e7⟩ := c8 ep hep
            rw [hinc'_ent]
            exact ⟨e1, e2, e3, e4, e5, round_part_append (es := [Entry.icmp t ie, Entry.report t rep])
              (fun e he s n h => by subst h; simp at he)
              e6 e7 (Nat.le_refl _) rfl rfl (Nat.le_refl _)⟩,
          by rw [hinc'_ent, rtoRecoveryPoint_append2_icmp_report]; exact c9,
          by rw [hinc'_proto]; exact c10,
          by rw [hinc'_proto]; exact c11,
          by rw [hinc'_ent, lossEpisode_append2_icmp_report]; exact c12,
          fun i0 s0 n0 hi0 hget hss y hy1 hy2 hocc => ?_, hrep⟩
        rw [hinc'_ent] at hi0 hget hss ⊢
        have hi0_lt : i0 < (entries inc.log).length :=
          lt_of_getElem?_append2_ne hget (by intro h0; cases h0) (by intro h0; cases h0)
        rw [getElem?_append2_lt hi0_lt] at hget
        rw [take_append2_le _ _ _ (by omega)] at hss
        have hres := c13 i0 s0 n0 hi0_lt hget hss y hy1 hy2 hocc
        dsimp only [inc', row'] at hres ⊢
        refine ⟨fun h => Eq.trans ?_ (hres.1 h), fun h => ?_⟩
        · apply sum_range_append2 (entries inc.log) (.icmp t ie) (.report t rep) i0 hi0_lt
          · simp [getElem?_append2_eq1]
          · simp [getElem?_append2_eq2]
          · intro k hk; rw [getElem?_append2_lt hk, take_append2_le _ _ _ (by omega)]
        · rw [maxSmss_append2_icmp_report (entries inc.log) t ie rep i0 hi0_lt]
          refine Nat.le_trans (Nat.le_of_eq ?_) (hres.2 h)
          apply sum_range_append2 (entries inc.log) (.icmp t ie) (.report t rep) i0 hi0_lt
          · simp [getElem?_append2_eq1]
          · simp [getElem?_append2_eq2]
          · intro k hk; rw [getElem?_append2_lt hk, take_append2_le _ _ _ (by omega)]
      ecn_sync := fun hft0 => by
        obtain ⟨e1, e2, e3, e4, e5, e6, e7, e9, e10⟩ := hrm.ecn_sync hft0
        refine ⟨by rw [hinc'_proto]; exact e1, by rw [hinc'_proto]; exact e2,
          by rw [hinc'_proto]; exact e3, by rw [hinc'_proto]; exact e4,
          by rw [hinc'_proto]; exact e5, by rw [hinc'_proto]; exact e6,
          by rw [hinc'_ent, reducedThisWindow_append2_icmp_report]; exact e7,
          fun hntw i0 x0 m0 hi0 hact hece hmay hnr c0 hc0 hcle hnt => ?_,
          by
            rw [hinc'_ent, hinc'_proto, TcpLayerTopInv.MarkerCovers, lastReductionOffset_append2_icmp_report,
              sentNew_append2_icmp_report]
            exact e10⟩
        rw [hinc'_ent] at hi0 hmay hnr hc0 hnt ⊢
        have hi0_lt : i0 < (entries inc.log).length :=
          lt_of_getElem?_append2_ne hi0 (by intro h0; cases h0) (by intro h0; cases h0)
        rw [getElem?_append2_lt hi0_lt] at hi0
        rw [take_append2_le _ _ _ (by omega)] at hmay hnr hc0
        rw [rtoAtReaction_append2_icmp _ _ _ _ _ _ i0 hi0_lt]
        exact e9 hntw i0 x0 m0 hi0 hact hece hmay hnr c0 hc0 hcle
          (fun j hij hj e' he' => hnt j hij (by simp; omega) e' (by rwa [getElem?_append2_lt hj]))
      owed_sync := fun hft0 => by rw [hinc'_proto]; exact hrm.owed_sync hft0
      syn_ack_peer_sync := fun hft0 hsr huna => by rw [hinc'_proto]; exact hrm.syn_ack_peer_sync hft0 hsr huna
      ecn_setup_syn_ack := fun hft0 hecn huna => by rw [hinc'_proto]; exact hrm.ecn_setup_syn_ack hft0 hecn huna
      urgent_sync := fun hft0 => by
        rw [hinc'_proto, hinc'_ent, urgentEndOffset_append2_icmp_report]; exact hrm.urgent_sync hft0
      alive_sync := fun hft0 => by rw [hinc'_proto]; exact hrm.alive_sync hft0
      ack_allowance_sync := fun hft0 hns => by rw [hinc'_proto]; exact hrm.ack_allowance_sync hft0 hns
      retrans_sync := fun hft0 hlt => by
        have hout := outstanding_una_of_snd_sync hiss_eq huna_eq hnxt_eq hlt hf_i.2.2.2.2.2.1
        obtain ⟨r1, r2, r3, r4⟩ := hrm.retrans_sync hft0 hlt
        refine ⟨by rw [hinc'_ent, stalledSince_append2_icmp_report _ _ _ _ _ _ hout]; exact r1,
          r2,
          fun hw0 => by
            rw [hinc'_ent, TcpLayerTopInv.rtoProbeSince_append2_keep _ _ _ _ _
              ⟨(fun _ _ h => by cases h), (fun _ _ _ h => by cases h), (fun _ _ h => by cases h)⟩
              ⟨(fun _ _ h => by cases h), (fun _ _ _ h => by cases h), (fun _ _ h => by cases h)⟩
              (probeTransmissions_append2_icmp_report _ _ _ _ _ _ hout)]
            exact r3 hw0,
          fun hr1 hron => by
            rw [hinc'_ent] at hron ⊢
            have hron0 : reportsOn tcpEndpointConfig (entries inc.log) = true := by
              unfold reportsOn settingsNow at hron ⊢
              rwa [Settings.read_append] at hron
            obtain ⟨k, tk, hss, hreach, hget⟩ := r4 hr1 hron0
            have hklt : k < (entries inc.log).length := (List.getElem?_eq_some_iff.mp hget).1
            exact ⟨k, tk, sameStall_append2_icmp_report _ _ _ _ _ _ _ hss,
              by rw [take_append2_le _ _ _ (by omega)]; exact hreach,
              by rwa [getElem?_append2_lt hklt]⟩⟩
      rto_sync := fun hft0 => by
        rw [hinc'_ent, rtoAfter_append2_icmp_report]; exact hrm.rto_sync hft0
      retrans_timer_ge_lastSend := fun hft0 hne hlt => by
        rw [hinc'_ent, lastSend_append2_icmp_report]; exact hrm.retrans_timer_ge_lastSend hft0 hne hlt
      last_send_rto := fun hft0 he y t0 r0 hout hls => by
        rw [hinc'_ent, lastSend_append2_icmp_report] at hls
        rw [hinc'_ent, rtoAfter_append2_icmp_report]
        rw [hinc'_proto] at he hout
        exact hrm.last_send_rto hft0 he y t0 r0 hout hls
      karn_sync := fun hft0 => by
        obtain ⟨k1, k2⟩ := hrm.karn_sync hft0
        rw [hinc'_ent]
        refine ⟨fun ha => ?_, fun hoff hnf i0 s0 n0 hi0 hget hss honce y hy1 hy2 hocc => ?_⟩
        · obtain ⟨h1, h2, i0, s0, n0, hi0, hget, hs_at, hss, honce, hocc⟩ := k1 ha
          exact ⟨h1, h2, i0, s0, n0, by simp; omega, by rwa [getElem?_append2_lt hi0], hs_at,
            by rwa [take_append2_le _ _ _ (by omega)],
            (sentOnce_append2_icmp_report inc.agreed (entries inc.log) t ie rep hi0 s0).mpr honce, hocc⟩
        · have hi0_lt : i0 < (entries inc.log).length :=
            lt_of_getElem?_append2_ne hget (by intro h0; cases h0) (by intro h0; cases h0)
          rw [getElem?_append2_lt hi0_lt] at hget
          rw [take_append2_le _ _ _ (by omega)] at hss
          have honce' := (sentOnce_append2_icmp_report inc.agreed (entries inc.log) t ie rep hi0_lt s0).mp honce
          rcases k2 hoff hnf i0 s0 n0 hi0_lt hget hss honce' y hy1 hy2 hocc with
            ⟨k0, tk, rk, hik, hklt, hgetk⟩ | ⟨k0, ek, hik, hklt, hgetk, hm⟩
          · exact Or.inl ⟨k0, tk, rk, hik, by simp; omega, by rwa [getElem?_append2_lt hklt]⟩
          · refine Or.inr ⟨k0, ek, hik, by simp; omega, by rwa [getElem?_append2_lt hklt], ?_⟩
            cases ek with
            | lossDetected _ _ | timerExpired _ => exact hm
            | sent z m =>
              rw [take_append2_le _ _ _ (by omega)]; exact hm
            | _ => exact hm
      sent_before := fun hft0 => by rw [hinc'_proto]; exact hrm.sent_before hft0
      written_eq := fun hft0 => by rw [hinc'_ent, written_append2_icmp_report, sentNew_append2_icmp_report]; exact hrm.written_eq hft0
      send_buf_bytes := fun hft0 => by rw [hinc'_ent, sendStream_append2_icmp_report]; exact hrm.send_buf_bytes hft0
      recv_buf_bytes := fun hft0 hns => by rw [hinc'_ent, hinc'_proto, receivedStream_append2_icmp_report]; exact hrm.recv_buf_bytes hft0 hns
      recv_early_bytes := fun hft0 hns => by rw [hinc'_proto]; exact hrm.recv_early_bytes hft0 hns }
  have hsub_ne : ∀ n, n ≠ nm → subLog n (toHostLog (l ++ es)) = subLog n (toHostLog l) := fun n hne => by
    rw [hthl, TcpLayerTopHandshakeHostLog.subLog_append]; simp [subLog, Ne.symm hne]
  have hrm_other : ∀ n r0 c0, n ≠ nm → RowMatchesInc (bufLaw laws) (runsLaw laws) l n r0 c0 →
      RowMatchesInc (bufLaw laws) (runsLaw laws) (l ++ es) n r0 c0 := fun n r0 c0 hne hm =>
    { hm with
      in_names := (hnames_iff n).mpr hm.in_names
      listen_sync := fun hl =>
        let ⟨a1, a2, a3, a4, a5, a6⟩ := hm.listen_sync hl
        ⟨a1, a2, a3, by rw [haw_eq]; exact a4, a5, by rw [hsub_ne n hne]; exact a6⟩
      syn_recv_listen_carried := fun received passive restored => by
        rw [haw_eq]
        exact hm.syn_recv_listen_carried received passive restored }
  have hrm_other_back : ∀ n r0 c0, n ≠ nm → RowMatchesInc (bufLaw laws) (runsLaw laws) (l ++ es) n r0 c0 →
      RowMatchesInc (bufLaw laws) (runsLaw laws) l n r0 c0 := fun n r0 c0 hne hm =>
    { hm with
      in_names := (hnames_iff n).mp hm.in_names
      listen_sync := fun hl =>
        let ⟨a1, a2, a3, a4, a5, a6⟩ := hm.listen_sync hl
        ⟨a1, a2, a3, by rw [haw_eq] at a4; exact a4, a5, by rw [hsub_ne n hne] at a6; exact a6⟩
      syn_recv_listen_carried := fun received passive restored => by
        have carried := hm.syn_recv_listen_carried received passive restored
        rw [haw_eq] at carried
        exact carried }
  -- `upsertReport` match for `row'`'s `rowPendingReports`
  have huniq_icmp : ∀ r1 r2, (nm, r1) ∈ prs → (nm, r2) ∈ prs →
      (∃ v1 k1 c1, r1 = .icmp v1 k1 c1) → (∃ v2 k2 c2, r2 = .icmp v2 k2 c2) → r1 = r2 := by
    intro r1 r2 hm1 hm2 ⟨v1, k1, c1, hr1⟩ ⟨v2, k2, c2, hr2⟩
    obtain ⟨j1, rj1, hs1, hid1, hp1⟩ := (hprs_mem nm r1).mp hm1
    obtain ⟨j2, rj2, hs2, hid2, hp2⟩ := (hprs_mem nm r2).mp hm2
    have hj1 : j1 = at_ := congrArg fictionet_interface_streams.tcp.TcpName.row (tcpNameId_inj hid1)
    have hj2 : j2 = at_ := congrArg fictionet_interface_streams.tcp.TcpName.row (tcpNameId_inj hid2)
    subst j1; subst j2
    obtain ⟨_, _, _, hrow1⟩ := hs1; obtain ⟨_, _, _, hrow2⟩ := hs2; obtain ⟨_, _, _, hrow0⟩ := hslot
    rw [hrow0] at hrow1 hrow2
    obtain rfl := Option.some.inj (ok_inj hrow1)
    obtain rfl := Option.some.inj (ok_inj hrow2)
    subst hr1; subst hr2
    exact ((rowPendingReports_icmp row v1 k1 c1).mp hp1).2.trans
      ((rowPendingReports_icmp row v2 k2 c2).mp hp2).2.symm
  obtain ⟨hprs'_nd, hprs'_mem⟩ := upsertReport_icmp_spec prs nm ie.ipv6 ie.type ie.code hprs_nd huniq_icmp
  have hrow'_pend_mem : ∀ r0, r0 ∈ rowPendingReports row' ↔
      r0 = rep ∨ (r0 ∈ rowPendingReports row ∧ ¬ ∃ v6' k' c', r0 = .icmp v6' k' c') := by
    intro r0
    let newReport : conn.IcmpReport :=
      { active := true, ipv6 := v6, kind := msg.kind, code := msg.code }
    have sameQueue : rowPendingReports row' =
        rowPendingReports { row with reports.icmp := newReport } := rfl
    rw [sameQueue, rowPendingReports_replace_icmp row newReport rfl]
    simp only [newReport, rep, ie, hv6_eq, hkind_eq, hcode_eq]
  have hClk' : ClockInv mem laws config.receive_bytes key s' (l ++ es) :=
    { key_eq := hf_k.trans hRel.clock_inv.key_eq, non_decreasing := hnd',
      clock_eq := by rw [hf_clk, hlat_eq, ht_eq_eff],
      host_time_le := fun e0 he0 ta hta => by
        rw [hf_clk]
        rw [hthl, List.mem_append, List.mem_cons, List.mem_singleton] at he0
        rcases he0 with hm | rfl | rfl
        · exact Nat.le_trans (hRel.clock_inv.host_time_le e0 hm ta hta) hclk_le
        · simp only [x1, HostEv.time, Ev.time, Entry.time, Option.some.injEq] at hta; rw [← hta, ht_eq_eff]
        · simp only [x2, HostEv.time, Ev.time, Entry.time, Option.some.injEq] at hta; rw [← hta, ht_eq_eff]
      owed_cap_pos := by rw [hf_o]; exact hRel.clock_inv.owed_cap_pos
      owed_cap_ok := by rw [hf_o]; exact hRel.clock_inv.owed_cap_ok
      owed_len_le := by rw [hf_o, hf_ol]; exact hRel.clock_inv.owed_len_le
      owed_start_lt := by rw [hf_o, hf_os]; exact hRel.clock_inv.owed_start_lt
      turn_bound := fun n hn hp => by rw [hf_t]; exact hRel.clock_inv.turn_bound n (hcnt_eq.symm.trans hn) hp
      deferred_clock := fun hne => by
        rw [hf_da, hf_clk]; exact Nat.le_trans (hRel.clock_inv.deferred_clock (by rwa [← hf_dm])) hclk_le
      row_now_le := fun j rj hsj => by
        rw [hf_clk]
        rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
        · exact Nat.le_trans (hRel.clock_inv.row_now_le at_ row hslot) hclk_le
        · exact Nat.le_trans (hRel.clock_inv.row_now_le j rj hsj) hclk_le
      row_ecn_hold_clock := fun j rj hsj => by
        rw [hf_clk]
        rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
        · exact (hRel.clock_inv.row_ecn_hold_clock at_ row hslot).of_frame rfl id rfl hclk_le
        · exact (hRel.clock_inv.row_ecn_hold_clock j rj hsj).clock_mono hclk_le }
  have hQ' : HostQueueInv mem laws s' (l ++ es) :=
    { owed_match := by
        rw [howed_eq]
        obtain ⟨ost, h1, h2, h3, h4, h5, h6⟩ := hRel.host_queue.owed_match
        refine ⟨ost, h1, by rw [hf_ol]; exact h2,
          fun k hk => by rw [hf_o, hf_os]; exact h3 k (by rwa [← hf_ol]), h4, ?_, ?_⟩
        · intro n entry hmem
          obtain ⟨j, rj, ends0, sq, tos, hop, tsp, tsv, tse, hsj, hid, hrst, hm⟩ := h5 n entry hmem
          by_cases hja : j = at_
          · subst j; obtain ⟨_, _, _, hr1⟩ := hslot; obtain ⟨_, _, _, hr2⟩ := hsj
            rw [hr1] at hr2; obtain rfl := Option.some.inj (ok_inj hr2)
            exact ⟨at_, row', ends0, sq, tos, hop, tsp, tsv, tse, (hslot_cases at_ row').mpr (Or.inl ⟨rfl, rfl⟩), hid, hrst, hm⟩
          · exact ⟨j, rj, ends0, sq, tos, hop, tsp, tsv, tse, (hslot_cases j rj).mpr (Or.inr ⟨hja, hsj⟩), hid, hrst, hm⟩
        · intro j rj ends0 sq tos hop tsp tsv tse hsj hrst
          rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
          · exact h6 at_ row ends0 sq tos hop tsp tsv tse hslot hrst
          · exact h6 j rj ends0 sq tos hop tsp tsv tse hsj hrst
      deferred_rows_sync := fun ⟨j, rj, hsj, hst, hcd⟩ => by
        rw [hf_dm]
        rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
        · exact hRel.host_queue.deferred_rows_sync ⟨at_, row, hslot, hst, hcd⟩
        · exact hRel.host_queue.deferred_rows_sync ⟨j, rj, hsj, hst, hcd⟩
      deferred_row_logged := fun j rj hsj hne hcd => by
        rw [hf_da]
        rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
        · exact List.mem_append_left _ (hRel.host_queue.deferred_row_logged at_ row hslot hne hcd)
        · exact List.mem_append_left _ (hRel.host_queue.deferred_row_logged j rj hsj hne hcd)
      deferred_owed_imp := fun hne => by rw [hf_ol]; exact hRel.host_queue.deferred_owed_imp (by rwa [← hf_dm])
      deferred_mask_bits := by rw [hf_dm]; exact hRel.host_queue.deferred_mask_bits
      deferred_at_far := fun hz => by rw [hf_da]; exact hRel.host_queue.deferred_at_far (by rwa [← hf_dm])
      reports_owed_sound := fun hf => by rw [hf_ro] at hf; cases hf
      advice_owed_sound := fun hf j rj hsj => by
        rw [hf_ao] at hf
        rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
        · exact hRel.host_queue.advice_owed_sound hf at_ row hslot
        · exact hRel.host_queue.advice_owed_sound hf j rj hsj
      pending_reports_match := by
        refine ⟨prs', hprs'_eq, hprs'_nd, ?_, ?_⟩
        · intro j rj hsj
          rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
          · refine ⟨fun _ hnil => ?_, fun _ => rfl⟩
            have hmem := (hrow'_pend_mem rep).mpr (Or.inl rfl)
            rw [hnil] at hmem; cases hmem
          · exact hprs_pend j rj hsj
        · intro n r0
          rw [hprs'_mem n r0]
          constructor
          · rintro (⟨rfl, rfl⟩ | ⟨hm, hni⟩)
            · exact ⟨at_, row', (hslot_cases at_ row').mpr (Or.inl ⟨rfl, rfl⟩), rfl, (hrow'_pend_mem rep).mpr (Or.inl rfl)⟩
            · obtain ⟨j, rj, hsj, hid, hp⟩ := (hprs_mem n r0).mp hm
              by_cases hja : j = at_
              · subst j; obtain ⟨_, _, _, hr1⟩ := hslot; obtain ⟨_, _, _, hr2⟩ := hsj
                rw [hr1] at hr2; obtain rfl := Option.some.inj (ok_inj hr2)
                subst hid
                exact ⟨at_, row', (hslot_cases at_ row').mpr (Or.inl ⟨rfl, rfl⟩), rfl,
                  (hrow'_pend_mem r0).mpr (Or.inr ⟨hp, fun hex => hni ⟨rfl, hex⟩⟩)⟩
              · exact ⟨j, rj, (hslot_cases j rj).mpr (Or.inr ⟨hja, hsj⟩), hid, hp⟩
          · rintro ⟨j, rj, hsj, hid, hp⟩
            rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨hja, hsj⟩
            · subst hid
              rcases (hrow'_pend_mem r0).mp hp with rfl | ⟨hp0, hni⟩
              · exact Or.inl ⟨rfl, rfl⟩
              · exact Or.inr ⟨(hprs_mem nm r0).mpr ⟨at_, row, hslot, rfl, hp0⟩, fun ⟨_, hex⟩ => hni hex⟩
            · have hne_id := hslot_ne_nm j rj hja hsj
              exact Or.inr ⟨(hprs_mem n r0).mpr ⟨j, rj, hsj, hid, hp⟩, fun ⟨heq, _⟩ => hne_id (hid.trans heq)⟩ }
  have hact_cases : ∀ j rj c0, ActiveRowInc mem laws s' cs' (l ++ es) j rj c0 →
      (at_ = j ∧ row' = rj ∧ inc' = c0) ∨ (j ≠ at_ ∧ ActiveRowInc mem laws s cs l j rj c0) := by
    rintro j rj c0 ⟨hsj, hne, hlast, hm0⟩
    rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨hja, hsj⟩
    · simp only [cs', show slotRecordId at_ row' = nm from rfl, ↓reduceIte] at hlast
      rw [List.getLast?_append_of_ne_nil _ (by simp), List.getLast?_singleton, Option.some.injEq] at hlast
      exact Or.inl ⟨rfl, rfl, hlast⟩
    · have hne_id := hslot_ne_nm j rj hja hsj
      simp only [cs', hne_id, ↓reduceIte] at hlast
      exact Or.inr ⟨hja, hsj, hne, hlast, hrm_other_back _ _ _ hne_id hm0⟩
  have hlistenClean : ∀ n ∈ names (toHostLog (l ++ es)), ∀ c0 ∈ cs' n,
      nextStart c0.toConn = .listen → proj (entries (startPrefix c0.agreed c0.log)) = [] := by
    intro n named c0 member next
    have oldNamed := (hnames_iff n).mp named
    by_cases same : n = nm
    · subst n
      simp only [cs', ↓reduceIte, List.mem_append, List.mem_singleton] at member
      rcases member with previous | rfl
      · exact hrows.listen_start_clean nm oldNamed c0
          (by rw [hcs_nm]; exact List.mem_append_left _ previous) next
      · have nextSame : nextStart inc'.toConn = nextStart inc.toConn := by
          unfold nextStart
          rw [show inc'.toConn.proto = inc.toConn.proto from hinc'_proto]
        rw [Uniq.startPrefix_proj_protoRel (a₁ := inc'.agreed) (a₂ := inc.agreed)
          (l₁ := inc'.log) (l₂ := inc.log) (Or.inl hinc'_proto)]
        exact hrows.listen_start_clean nm oldNamed inc hinc_mem (nextSame ▸ next)
    · simp only [cs', same, ↓reduceIte] at member
      exact hrows.listen_start_clean n oldNamed c0 member next
  have hRows' : RowsInv mem laws config key s' cs' (l ++ es) :=
    { count_ok := by obtain ⟨n, h1, h2⟩ := hrows.count_ok; exact ⟨n, hcnt_eq.trans h1, h2⟩
      listen_start_clean := hlistenClean
      gen_mono := fun j rj g hsj hmem => by
        rw [hnames_iff] at hmem
        rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
        · exact hrows.gen_mono at_ row g hslot hmem
        · exact hrows.gen_mono j rj g hsj hmem
      cold_mask_sound := fun j rj hsj => by
        rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
        · exact hrows.cold_mask_sound at_ row hslot
        · exact hrows.cold_mask_sound j rj hsj
      live_no_reset := fun j rj hsj hne => by
        rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
        · exact hrows.live_no_reset at_ row hslot hne
        · exact hrows.live_no_reset j rj hsj hne
      live_no_close_report := fun j rj hsj hne => by
        rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
        · exact hrows.live_no_close_report at_ row hslot hne
        · exact hrows.live_no_close_report j rj hsj hne
      est_fin_none := fun j rj hsj => by
        rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
        · exact hrows.est_fin_none at_ row hslot
        · exact hrows.est_fin_none j rj hsj
      est_recv_fin := fun j rj hsj => by
        rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
        · exact hrows.est_recv_fin at_ row hslot
        · exact hrows.est_recv_fin j rj hsj
      rx_shift_eq := fun j rj hsj => by
        rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
        · exact hrows.rx_shift_eq at_ row hslot
        · exact hrows.rx_shift_eq j rj hsj
      retrans_limits_wf := fun j rj hsj => by
        rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
        · exact hrows.retrans_limits_wf at_ row hslot
        · exact hrows.retrans_limits_wf j rj hsj
      syn_una_iss_sync := fun j rj hsj hft0 => by
        rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
        · exact hrows.syn_una_iss_sync at_ row hslot hft0
        · exact hrows.syn_una_iss_sync j rj hsj hft0
      ts_offset_sync := fun j rj hsj hft0 => by
        rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
        · exact hrows.ts_offset_sync at_ row hslot hft0
        · exact hrows.ts_offset_sync j rj hsj hft0
      receive_shift_sync := fun j rj hsj hft0 => by
        rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
        · exact hrows.receive_shift_sync at_ row hslot hft0
        · exact hrows.receive_shift_sync j rj hsj hft0
      pre_sync_clean := fun j rj hsj => by
        rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
        · exact hrows.pre_sync_clean at_ row hslot
        · exact hrows.pre_sync_clean j rj hsj
      send_max_le_buf := fun j rj hsj hft0 => by
        rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
        · exact hrows.send_max_le_buf at_ row hslot hft0
        · exact hrows.send_max_le_buf j rj hsj hft0
      reopen_no_syn_data := fun n hn c0 hc0 y m hcar => by
        rw [hnames_iff] at hn
        by_cases hnn : n = nm
        · subst n; simp only [cs', ↓reduceIte, List.mem_append, List.mem_singleton] at hc0
          rcases hc0 with hi | rfl
          · exact hrows.reopen_no_syn_data nm hn c0 (by rw [hcs_nm]; exact List.mem_append_left _ hi) y m hcar
          · exact hrows.reopen_no_syn_data nm hn inc hinc_mem y m hcar
        · simp only [cs', hnn, ↓reduceIte] at hc0
          exact hrows.reopen_no_syn_data n hn c0 hc0 y m hcar
      all_syns_ws := fun n hn c0 hc0 hnc => by
        rw [hnames_iff] at hn
        by_cases hnn : n = nm
        · subst n; simp only [cs', ↓reduceIte, List.mem_append, List.mem_singleton] at hc0
          rcases hc0 with hi | rfl
          · exact hrows.all_syns_ws nm hn c0 (by rw [hcs_nm]; exact List.mem_append_left _ hi) hnc
          · rw [hinc'_proto] at hnc ⊢; exact hrows.all_syns_ws nm hn inc hinc_mem hnc
        · simp only [cs', hnn, ↓reduceIte] at hc0
          exact hrows.all_syns_ws n hn c0 hc0 hnc
      slot_wf := fun j rj hsj => by
        rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨hja, hsj⟩
        · refine ⟨hwf_i.1, hwf_i.2.1, hwf_i.2.2.1, hwf_i.2.2.2.1, hwf_i.2.2.2.2.1, hwf_i.2.2.2.2.2.1,
            hwf_i.2.2.2.2.2.2.1, hwf_i.2.2.2.2.2.2.2.1, hwf_i.2.2.2.2.2.2.2.2.1, hwf_i.2.2.2.2.2.2.2.2.2.1,
            hwf_i.2.2.2.2.2.2.2.2.2.2.1, hwf_i.2.2.2.2.2.2.2.2.2.2.2.1, hwf_i.2.2.2.2.2.2.2.2.2.2.2.2.1,
            fun hcl => absurd hcl hne_cl,
            fun hl => by rw [hl] at hft; exact False.elim hft,
            fun _ => by
              obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17,
                f18, f19, f20, f21, f22, f23, f24, f25, f26, f27, f28, f29, _⟩ := hf_i
              exact ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17,
                f18, f19, f20, f21, f22, f23, f24, f25, f26, f27, f28, f29,
                inc', by simp [cs', show slotRecordId at_ row' = nm from rfl], hrm', hgen_pos⟩⟩
        · have hwf := hrows.slot_wf j rj hsj
          have hne_id := hslot_ne_nm j rj hja hsj
          refine ⟨hwf.1, hwf.2.1, hwf.2.2.1, hwf.2.2.2.1, hwf.2.2.2.2.1, hwf.2.2.2.2.2.1,
            hwf.2.2.2.2.2.2.1, hwf.2.2.2.2.2.2.2.1, hwf.2.2.2.2.2.2.2.2.1, hwf.2.2.2.2.2.2.2.2.2.1,
            hwf.2.2.2.2.2.2.2.2.2.2.1, hwf.2.2.2.2.2.2.2.2.2.2.2.1, hwf.2.2.2.2.2.2.2.2.2.2.2.2.1,
            hwf.2.2.2.2.2.2.2.2.2.2.2.2.2.1, ?_, ?_⟩
          · intro hl; obtain ⟨hw, c0, hgl, hm, hgp⟩ := hwf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hl
            exact ⟨hw, c0, by simp [cs', hne_id, hgl], hrm_other _ _ _ hne_id hm, hgp⟩
          · intro hft0
            obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17,
              f18, f19, f20, f21, f22, f23, f24, f25, f26, f27, f28, f29, c0, hgl, hm, hgp⟩ :=
              hwf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hft0
            exact ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17,
              f18, f19, f20, f21, f22, f23, f24, f25, f26, f27, f28, f29,
              c0, by simp [cs', hne_id, hgl], hrm_other _ _ _ hne_id hm, hgp⟩
      closed_inc_ended := fun n hn c0 hc0 hnot_own => by
        rw [hnames_iff] at hn
        have hc0_old : c0 ∈ cs n := by
          by_cases hnn : n = nm
          · subst n; simp only [cs', ↓reduceIte, List.mem_append, List.mem_singleton] at hc0
            rcases hc0 with hi | rfl
            · rw [hcs_nm]; exact List.mem_append_left _ hi
            · exact False.elim (hnot_own ⟨at_, row', (hslot_cases at_ row').mpr (Or.inl ⟨rfl, rfl⟩), hne_cl, rfl, hrm'⟩)
          · simp only [cs', hnn, ↓reduceIte] at hc0; exact hc0
        have hnot_own_old : ¬ ActiveRowOwns mem laws s l n c0 := by
          rintro ⟨j, rj, hsj, hne_j, hid, hm_j⟩
          by_cases hja : j = at_
          · subst j; obtain ⟨_, _, _, hr1⟩ := hslot; obtain ⟨_, _, _, hr2⟩ := hsj
            rw [hr1] at hr2; obtain rfl := Option.some.inj (ok_inj hr2)
            subst hid
            simp only [cs', show slotRecordId at_ row = nm from rfl, ↓reduceIte, List.mem_append, List.mem_singleton] at hc0
            rcases hc0 with hi | rfl
            · have hlink := hrec_nm.2.1; rw [hcs_nm, List.map_append, List.map_singleton] at hlink
              have hend_init : ∀ (bef : Option (Conn Msg)) (xs0 : List (Conn Msg)) (z : Conn Msg),
                  Linked bef (xs0 ++ [z]) → ∀ a ∈ xs0, ended a.proto = true := by
                intro bef xs0 z hl
                induction xs0 generalizing bef with
                | nil => intro _ ha; cases ha
                | cons u us ih =>
                  cases us with
                  | nil => simp only [List.cons_append, List.nil_append, Linked] at hl; intro a ha; rw [List.mem_singleton] at ha; subst ha; exact hl.1.1
                  | cons v vs => simp only [List.cons_append, Linked] at hl; intro a ha; rcases List.mem_cons.mp ha with rfl | hr; exact hl.1.1; exact ih (some u) hl.2 a hr
              have he := hend_init none (init.map Inc.toConn) inc.toConn hlink c0.toConn (List.mem_map.mpr ⟨c0, hi, rfl⟩)
              exact absurd he (by simp [Inc.toConn, hm_j.not_ended])
            · exact hnot_own ⟨at_, row', (hslot_cases at_ row').mpr (Or.inl ⟨rfl, rfl⟩), hne_cl, rfl, hrm'⟩
          · exact hnot_own ⟨j, rj, (hslot_cases j rj).mpr (Or.inr ⟨hja, hsj⟩), hne_j, hid,
              hrm_other _ _ _ (hid ▸ hslot_ne_nm j rj hja hsj) hm_j⟩
        obtain ⟨hend, hrest, hack⟩ := hrows.closed_inc_ended n hn c0 hc0_old hnot_own_old
        refine ⟨hend, hrest, fun hrec' => ?_⟩
        rw [hlat_eq] at hrec'
        have hht' : ∀ e0 ∈ toHostLog (l ++ es), ∀ ta, e0.time = some ta → ta ≤ t := fun e0 he0 ta hta => by
          have := hClk'.host_time_le e0 he0 ta hta; rwa [hf_clk, ← ht_eq_eff] at this
        have hack' := Uniq.ackDeadlinesOkCalls_of_recoverable hreads' hht' hrec' ((hnames_iff n).mpr hn)
          (fun c1 hc1 y m hcar => by
            by_cases hnn : n = nm
            · subst n; simp only [cs', ↓reduceIte, List.mem_append, List.mem_singleton] at hc1
              rcases hc1 with hi | rfl
              · exact hrows.reopen_no_syn_data nm hn c1 (by rw [hcs_nm]; exact List.mem_append_left _ hi) y m hcar
              · exact hrows.reopen_no_syn_data nm hn inc hinc_mem y m hcar
            · simp only [cs', hnn, ↓reduceIte] at hc1; exact hrows.reopen_no_syn_data n hn c1 hc1 y m hcar)
          (hlistenClean n ((hnames_iff n).mpr hn)) hc0
          (fun hnc => by
            by_cases hnn : n = nm
            · subst n; simp only [cs', ↓reduceIte, List.mem_append, List.mem_singleton] at hc0
              rcases hc0 with hi | rfl
              · exact hrows.all_syns_ws nm hn c0 (by rw [hcs_nm]; exact List.mem_append_left _ hi) hnc
              · rw [hinc'_proto] at hnc ⊢; exact hrows.all_syns_ws nm hn inc hinc_mem hnc
            · simp only [cs', hnn, ↓reduceIte] at hc0; exact hrows.all_syns_ws n hn c0 hc0 hnc)
        obtain ⟨net0, _, htr0, _⟩ := hrest
        exact ⟨hack', finishedAckOkCalls_of_ended_of_ackDeadlinesOkCalls htr0.2.2.2.2.1 hend hack'⟩
      unique_tcb := fun i1 i2 r1 r2 hne hs1 hs2 hft1 hft2 => by
        rcases (hslot_cases i1 r1).mp hs1 with ⟨rfl, rfl⟩ | ⟨_, hs1⟩
        · rcases (hslot_cases i2 r2).mp hs2 with ⟨rfl, rfl⟩ | ⟨_, hs2⟩
          · exact absurd rfl hne
          · exact hrows.unique_tcb at_ i2 row r2 hne hslot hs2 hft1 hft2
        · rcases (hslot_cases i2 r2).mp hs2 with ⟨rfl, rfl⟩ | ⟨_, hs2⟩
          · exact hrows.unique_tcb i1 at_ r1 row hne hs1 hslot hft1 hft2
          · exact hrows.unique_tcb i1 i2 r1 r2 hne hs1 hs2 hft1 hft2
      unique_listen := fun i1 i2 r1 r2 hne hs1 hs2 hl1 hl2 hp => by
        rcases (hslot_cases i1 r1).mp hs1 with ⟨rfl, rfl⟩ | ⟨_, hs1⟩
        · rw [hl1] at hft; exact False.elim hft
        · rcases (hslot_cases i2 r2).mp hs2 with ⟨rfl, rfl⟩ | ⟨_, hs2⟩
          · rw [hl2] at hft; exact False.elim hft
          · exact hrows.unique_listen i1 i2 r1 r2 hne hs1 hs2 hl1 hl2 hp
      reopen_saved_sync := fun j rj c0 ha hftw => by
        rcases hact_cases j rj c0 ha with ⟨rfl, rfl, rfl⟩ | ⟨hja, ha0⟩
        · obtain ⟨state, reopened, sv, pre, prev, saved, hcs_eq, body, bodySeat⟩ :=
            hrows.reopen_saved_sync at_ row inc ⟨hslot, hne_cl, hinc_last, hrm⟩ hftw
          have hinit_eq : init = pre ++ [prev] := by
            have h1 : init ++ [inc] = (pre ++ [prev]) ++ [inc] := by
              rw [← hcs_nm, hcs_eq]; simp [List.append_assoc]
            exact List.append_cancel_right h1
          refine ⟨state, reopened, sv, pre, prev, saved, ?_, ?_, by reopen_seat bodySeat⟩
          · simp [cs', show slotRecordId at_ row' = nm from rfl, hinit_eq, List.append_assoc]
          · change TcpLayerTopTimersTickSlot.ReopenBody config key inc' prev sv row.settings
              row.reopen.prev_max row.ends ((bufLaw laws).view row.recv_buffer.storage).length
              row.now.val
            unfold TcpLayerTopTimersTickSlot.ReopenBody at body ⊢
            rw [show inc'.pair = inc.pair from rfl, hinc'_ent]
            have foldSame : ∀ initial : Settings,
                Settings.read initial (entries inc.log ++ [.icmp t ie, .report t rep]) =
                  Settings.read initial (entries inc.log) := by
              intro initial
              rw [Settings.read_append]
              rfl
            have observers :
                nagleOn tcpEndpointConfig (entries inc.log ++ [.icmp t ie, .report t rep]) =
                    nagleOn tcpEndpointConfig (entries inc.log) ∧
                cubicOn (entries inc.log ++ [.icmp t ie, .report t rep]) =
                    cubicOn (entries inc.log) ∧
                r2Now tcpEndpointConfig (entries inc.log ++ [.icmp t ie, .report t rep]) =
                    r2Now tcpEndpointConfig (entries inc.log) ∧
                userTimeoutNow (entries inc.log ++ [.icmp t ie, .report t rep]) =
                    userTimeoutNow (entries inc.log) ∧
                keepAliveNow tcpEndpointConfig (entries inc.log ++ [.icmp t ie, .report t rep]) =
                    keepAliveNow tcpEndpointConfig (entries inc.log) ∧
                reportsOn tcpEndpointConfig (entries inc.log ++ [.icmp t ie, .report t rep]) =
                    reportsOn tcpEndpointConfig (entries inc.log) ∧
                diffservNow tcpEndpointConfig (entries inc.log ++ [.icmp t ie, .report t rep]) =
                    diffservNow tcpEndpointConfig (entries inc.log) ∧
                ttlNow tcpEndpointConfig (entries inc.log ++ [.icmp t ie, .report t rep]) =
                    ttlNow tcpEndpointConfig (entries inc.log) := by
              simp only [nagleOn, cubicOn, r2Now, userTimeoutNow, keepAliveNow, reportsOn,
                diffservNow, ttlNow, settingsNow, foldSame, lastCall_append2_icmp_report, and_self]
            obtain ⟨nagle, cubic, r2, ut, ka, reports, diffserv, ttl⟩ := observers
            rw [nagle, cubic, r2, ut, ka, reports, diffserv, ttl]
            exact body
        · obtain ⟨state, reopened, sv, pre, prev, saved, hcs_eq, body, bodySeat⟩ :=
            hrows.reopen_saved_sync j rj c0 ha0 hftw
          exact ⟨state, reopened, sv, pre, prev, saved,
            by simp [cs', hslot_ne_nm j rj hja ha0.1, hcs_eq], body, bodySeat⟩ }
  have hNb' : NotBeforeInv mem laws s' cs' (l ++ es) :=
    { rto_floor := fun j rj c0 ha hne => by
        rcases hact_cases j rj c0 ha with ⟨rfl, rfl, rfl⟩ | ⟨-, ha0⟩
        · exact hnb.rto_floor at_ row inc ⟨hslot, hne_cl, hinc_last, hrm⟩ hne
        · exact hnb.rto_floor j rj c0 ha0 hne
      persist_floor := fun j rj c0 ha hne => by
        rcases hact_cases j rj c0 ha with ⟨rfl, rfl, rfl⟩ | ⟨-, ha0⟩
        · exact hnb.persist_floor at_ row inc ⟨hslot, hne_cl, hinc_last, hrm⟩ hne
        · exact hnb.persist_floor j rj c0 ha0 hne
      persist_at_una := fun j rj c0 ha => by
        rcases hact_cases j rj c0 ha with ⟨rfl, rfl, rfl⟩ | ⟨-, ha0⟩
        · exact (hnb.persist_at_una at_ row inc ⟨hslot, hne_cl, hinc_last, hrm⟩).clock_mono
            (by rw [hf_clk]; exact hclk_le)
        · exact (hnb.persist_at_una j rj c0 ha0).clock_mono (by rw [hf_clk]; exact hclk_le)
      time_wait_exact := fun j rj c0 ha htw => by
        rcases hact_cases j rj c0 ha with ⟨rfl, rfl, rfl⟩ | ⟨-, ha0⟩
        · rw [hinc'_proto]; exact hnb.time_wait_exact at_ row inc ⟨hslot, hne_cl, hinc_last, hrm⟩ htw
        · exact hnb.time_wait_exact j rj c0 ha0 htw
      time_wait_only := fun j rj hsj hntw => by
        rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
        · exact hnb.time_wait_only at_ row hslot hntw
        · exact hnb.time_wait_only j rj hsj hntw
      user_timeout_valid := fun j rj hsj hne => by
        rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
        · exact hnb.user_timeout_valid at_ row hslot hne
        · exact hnb.user_timeout_valid j rj hsj hne
      idle_positive_and_eligible := fun j rj hsj hne => by
        rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
        · exact hnb.idle_positive_and_eligible at_ row hslot hne
        · exact hnb.idle_positive_and_eligible j rj hsj hne
      idle_deadlines_exact := fun j rj hsj => by
        rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
        · exact hnb.idle_deadlines_exact at_ row hslot
        · exact hnb.idle_deadlines_exact j rj hsj
      rtt_min_floor := fun j rj hsj => by
        rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
        · exact hnb.rtt_min_floor at_ row hslot
        · exact hnb.rtt_min_floor j rj hsj
      timers_wake_eq := fun j rj hsj => by
        rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
        · exact hnb.timers_wake_eq at_ row hslot
        · exact hnb.timers_wake_eq j rj hsj }
  have hDue' : DueInv mem laws s' cs' (l ++ es) :=
    { owed_conn_replies := fun j rj c0 ha hne => by
        rcases hact_cases j rj c0 ha with ⟨rfl, rfl, rfl⟩ | ⟨-, ha0⟩
        · rw [hinc'_proto] at hne; exact hdue.owed_conn_replies at_ row inc ⟨hslot, hne_cl, hinc_last, hrm⟩ hne
        · exact hdue.owed_conn_replies j rj c0 ha0 hne
      active_open_syn_due := fun j rj c0 ha hss hnx => by
        rw [hf_clk]
        rcases hact_cases j rj c0 ha with ⟨rfl, rfl, rfl⟩ | ⟨-, ha0⟩
        · exact (hdue.active_open_syn_due at_ row inc ⟨hslot, hne_cl, hinc_last, hrm⟩ hss hnx).imp id
            (fun h => ⟨h.1, h.2.imp id (fun hfar => hfar.trans (Nat.add_le_add_right hclk_le _))⟩)
        · exact (hdue.active_open_syn_due j rj c0 ha0 hss hnx).imp id
            (fun h => ⟨h.1, h.2.imp id (fun hfar => hfar.trans (Nat.add_le_add_right hclk_le _))⟩)
      ack_deadline_armed := fun j rj c0 idx rx ha hidx hna hno => by
        rcases hact_cases j rj c0 ha with ⟨rfl, rfl, rfl⟩ | ⟨-, ha0⟩
        · rw [hinc'_proto] at hidx hna hno
          obtain ⟨a1, a2, a3, hdisj⟩ := hdue.ack_deadline_armed at_ row inc idx rx ⟨hslot, hne_cl, hinc_last, hrm⟩ hidx hna hno
          refine ⟨a1, a2, a3, ?_⟩
          rcases hdisj with d1 | ⟨d2a, d2b, hdef⟩ | d3
          · exact Or.inl d1
          · exact Or.inr (Or.inl ⟨d2a, d2b, hdef.imp ackDeferredBelow_append_right (fun hle => by rw [hf_clk]; omega)⟩)
          · exact Or.inr (Or.inr d3)
        · obtain ⟨a1, a2, a3, hdisj⟩ := hdue.ack_deadline_armed j rj c0 idx rx ha0 hidx hna hno
          refine ⟨a1, a2, a3, ?_⟩
          rcases hdisj with d1 | ⟨d2a, d2b, hdef⟩ | d3
          · exact Or.inl d1
          · exact Or.inr (Or.inl ⟨d2a, d2b, hdef.imp ackDeferredBelow_append_right (fun hle => by rw [hf_clk]; omega)⟩)
          · exact Or.inr (Or.inr d3)
      unacked_rto_armed := fun j rj c0 t0 ha heo => by
        rw [hf_clk]
        rcases hact_cases j rj c0 ha with ⟨rfl, rfl, rfl⟩ | ⟨-, ha0⟩
        · rw [hinc'_proto] at heo
          obtain ⟨hlt, hdisj⟩ := hdue.unacked_rto_armed at_ row inc t0 ⟨hslot, hne_cl, hinc_last, hrm⟩ heo
          dsimp only [row']
          exact ⟨hlt, hdisj.imp id (fun h2 => h2.imp id (fun hfar => hfar.clock_mono hclk_le))⟩
        · obtain ⟨hlt, hdisj⟩ := hdue.unacked_rto_armed j rj c0 t0 ha0 heo
          exact ⟨hlt, hdisj.imp id (fun h2 => h2.imp id (fun hfar => hfar.clock_mono hclk_le))⟩
      unacked_retransmit_armed := fun j rj c0 ha hlt => by
        rw [hf_clk]
        rcases hact_cases j rj c0 ha with ⟨rfl, rfl, rfl⟩ | ⟨-, ha0⟩
        · have h0 := hdue.unacked_retransmit_armed at_ row inc ⟨hslot, hne_cl, hinc_last, hrm⟩ hlt
          dsimp only [row']
          exact h0.imp id (fun h => h.imp (fun hfar => hfar.clock_mono hclk_le) id)
        · exact (hdue.unacked_retransmit_armed j rj c0 ha0 hlt).imp id
            (fun h => h.imp (fun hfar => hfar.clock_mono hclk_le) id)
      zwp_armed := fun j rj c0 b ha hpw hlen => by
        rw [hf_clk]
        rcases hact_cases j rj c0 ha with ⟨rfl, rfl, rfl⟩ | ⟨-, ha0⟩
        · rw [hinc'_proto] at hpw
          obtain ⟨h1, h2⟩ := hdue.zwp_armed at_ row inc b ⟨hslot, hne_cl, hinc_last, hrm⟩ hpw hlen
          dsimp only [row']
          exact ⟨fun heq => (h1 heq).imp id (fun h => h.imp id (fun hz3 => hz3.imp id (fun hfar => hfar.clock_mono hclk_le))),
                 fun hlt => (h2 hlt).imp id (fun h => h.imp id (fun hfar => hfar.clock_mono hclk_le))⟩
        · obtain ⟨h1, h2⟩ := hdue.zwp_armed j rj c0 b ha0 hpw hlen
          exact ⟨fun heq => (h1 heq).imp id (fun h => h.imp id (fun hz3 => hz3.imp id (fun hfar => hfar.clock_mono hclk_le))),
                 fun hlt => (h2 hlt).imp id (fun h => h.imp id (fun hfar => hfar.clock_mono hclk_le))⟩
      fin_queued_progress := fun j rj c0 ha hq => by
        rw [hf_clk]
        rcases hact_cases j rj c0 ha with ⟨rfl, rfl, rfl⟩ | ⟨-, ha0⟩
        · rcases hdue.fin_queued_progress at_ row inc ⟨hslot, hne_cl, hinc_last, hrm⟩ hq with d1 | d2 | d3 | d4
          · exact Or.inl d1
          · exact Or.inr (Or.inl d2)
          · exact Or.inr (Or.inr (Or.inl d3))
          · exact Or.inr (Or.inr (Or.inr (d4.trans (Nat.add_le_add_right hclk_le _))))
        · rcases hdue.fin_queued_progress j rj c0 ha0 hq with d1 | d2 | d3 | d4
          · exact Or.inl d1
          · exact Or.inr (Or.inl d2)
          · exact Or.inr (Or.inr (Or.inl d3))
          · exact Or.inr (Or.inr (Or.inr (by omega)))
      fin_queued_ready := fun j rj c0 ha queued acknowledged empty hfree => by
        rcases hact_cases j rj c0 ha with ⟨rfl, rfl, rfl⟩ | ⟨-, ha0⟩
        · exact hdue.fin_queued_ready at_ row inc ⟨hslot, hne_cl, hinc_last, hrm⟩ queued acknowledged empty hfree
        · exact hdue.fin_queued_ready j rj c0 ha0 queued acknowledged empty hfree
      unsent_progress := fun j rj c0 ha hft0 hns hlen huna => by
        rw [hf_clk]
        rcases hact_cases j rj c0 ha with ⟨rfl, rfl, rfl⟩ | ⟨-, ha0⟩
        · rcases hdue.unsent_progress at_ row inc ⟨hslot, hne_cl, hinc_last, hrm⟩ hft0 hns hlen huna with d1 | d2 | d3
          · exact Or.inl d1
          · exact Or.inr (Or.inl d2)
          · exact Or.inr (Or.inr (d3.trans (Nat.add_le_add_right hclk_le _)))
        · rcases hdue.unsent_progress j rj c0 ha0 hft0 hns hlen huna with d1 | d2 | d3
          · exact Or.inl d1
          · exact Or.inr (Or.inl d2)
          · exact Or.inr (Or.inr (by omega))
      pending_reset_tracked := fun j rj hsj hnr => by
        rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
        · exact hdue.pending_reset_tracked at_ row hslot hnr
        · exact hdue.pending_reset_tracked j rj hsj hnr
      pending_report_pullable := fun j rj c0 ha hnp => by
        rw [hf_ro]
        rcases hact_cases j rj c0 ha with ⟨rfl, rfl, rfl⟩ | ⟨-, ha0⟩
        · exact ⟨rfl, rfl⟩
        · exact ⟨(hdue.pending_report_pullable j rj c0 ha0 hnp).1, rfl⟩ }
  have hRel' : TcpTopRel mem laws config key s' (l ++ es) (h ++ xs) :=
    { kept := hKept', clock_inv := hClk', host_queue := hQ',
      witness := ⟨cs', hreads', hRows', hNb', hDue'⟩
      no_wire_close := by
        rw [hthl]
        exact hRel.no_wire_close.append
          ((NoWireClose.conn (by intro _ equal; cases equal)).append
            (NoWireClose.conn (by intro _ equal; cases equal)))
      open_first := by
        rw [hthl]
        exact hRel.open_first.append
          ((NoActiveOpen.conn (by intro _ _ _ _ equal; cases equal)).append
            (NoActiveOpen.conn (by intro _ _ _ _ equal; cases equal))) }
  have hAt : r.At t es := fun e0 he0 ta hta => by
    simp only [es, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at he0
    rcases he0 with rfl | rfl <;> (simp only [r, Rfc.time, tcpHostForm, HostCalls.form, ev1, ev2, x1,
      CallsEv.time, HostEv.time, Ev.time, Entry.time, Option.some.injEq] at hta; exact hta.symm)
  have hOT : OnTime r l es t t := by
    intro hrec
    obtain ⟨hack_l, hfin_l, hlive_l⟩ :=
      ackDeadlines_and_live_of_rel_recoverable hRel.clock_inv hreads hrows (by rw [ht_eq_eff]; exact hclk_le) hrec
    refine recoverable_of_rel_at hClk' hQ' hreads' hRows' (by rw [hf_clk, ht_eq_eff])
      ?_ ?_ ?_ hKept'.allowed.2.2.2.2.1
    · intro n hn c0 hc0
      rw [hnames_iff] at hn
      by_cases hnn : n = nm
      · subst n; simp only [cs', ↓reduceIte, List.mem_append, List.mem_singleton] at hc0
        rcases hc0 with hi | rfl
        · exact ackDeadlinesOkCalls_append_right (hack_l nm hn c0 (by rw [hcs_nm]; exact List.mem_append_left _ hi))
        · rw [hinc'_proto]; exact ackDeadlinesOkCalls_append_right (hack_l nm hn inc hinc_mem)
      · simp only [cs', hnn, ↓reduceIte] at hc0
        exact ackDeadlinesOkCalls_append_right (hack_l n hn c0 hc0)
    · intro n hn c0 hc0 hna'
      have hend := (hRows'.closed_inc_ended n hn c0 hc0 hna').1
      rw [hnames_iff] at hn
      have hc0_old : c0 ∈ cs n := by
        by_cases hnn : n = nm
        · subst n; simp only [cs', ↓reduceIte, List.mem_append, List.mem_singleton] at hc0
          rcases hc0 with hi | rfl
          · rw [hcs_nm]; exact List.mem_append_left _ hi
          · rw [hinc'_proto, hrm.not_ended] at hend; cases hend
        · simp only [cs', hnn, ↓reduceIte] at hc0; exact hc0
      have hna_old : ¬ ActiveRowOwns mem laws s l n c0 := by
        rintro ⟨_, _, _, _, _, hm⟩; rw [hm.not_ended] at hend; cases hend
      exact finishedAckOkCalls_append_right (hfin_l n hn c0 hc0_old hna_old)
    · intro j rj c0 ha idx rx hidx hna
      rcases hact_cases j rj c0 ha with ⟨rfl, rfl, rfl⟩ | ⟨-, ha0⟩
      · rw [hinc'_proto] at hidx hna
        rcases hlive_l at_ row inc ⟨hslot, hne_cl, hinc_last, hrm⟩ idx rx hidx hna with
          ⟨k, tx, hik, hk, htm, hacks⟩ | hlt | hdb
        · exact Or.inl ⟨k, tx, hik, by rwa [hinc'_proto], htm.imp id ackDeferredBelow_append_right, by rwa [hinc'_proto]⟩
        · exact Or.inr (Or.inl hlt)
        · exact Or.inr (Or.inr (ackDeferredBelow_append_right hdb))
      · rcases hlive_l j rj c0 ha0 idx rx hidx hna with ⟨k, tx, hik, hk, htm, hacks⟩ | hlt | hdb
        · exact Or.inl ⟨k, tx, hik, hk, htm.imp id ackDeferredBelow_append_right, hacks⟩
        · exact Or.inr (Or.inl hlt)
        · exact Or.inr (Or.inr (ackDeferredBelow_append_right hdb))
  have hStep : TcpLayerTopRowsInvPlus.RecordsStep mem laws config key s cs s' (l ++ es) := by
    refine ⟨cs', hreads', hRows', hNb', hDue', fun hrec => ?_⟩
    intro j rj hsj
    rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨hja, hsj⟩
    · have old := hrec at_ row hslot
      rw [hcs_nm] at old
      simp only [cs', show slotRecordId at_ row' = nm from rfl, ↓reduceIte]
      let incMid : Inc Msg := { inc with own := inc.own ++ [x1.ev] }
      have hmid : entries incMid.log = entries inc.log ++ [.icmp t ie] := by
        show entries (inc.carried ++ (inc.own ++ [.entry (.icmp t ie)])) = _
        rw [← List.append_assoc, entries_snoc_icmp]; rfl
      have hlast : entries inc'.log = entries incMid.log ++ [.report t rep] := by
        rw [hinc'_ent, hmid]; simp
      have recMid : TcpLayerTopRowsInvPlus.RowRecords (runsLaw laws) row incMid :=
        rowRecords_of_icmp_note row.changed row.soft_error row.reports old.snoc_last rfl
          (Or.inl ⟨t, ie, rfl⟩) rfl hmid (fun _ _ h => nomatch h)
      exact TcpLayerTopRowsInvPlus.LastRecords.snoc
        (rowRecords_of_icmp_note true (some msg)
          { row.reports with
            icmp := { active := true, ipv6 := v6, kind := msg.kind, code := msg.code },
            pending := true }
          recMid rfl (Or.inr (Or.inl ⟨t, rep, rfl⟩)) rfl hlast (fun _ _ h => nomatch h))
        (old.saved.of_snoc (TcpLayerTopRowsInvPlus.ReopenKept.of_same rfl rfl))
    · have hne_id := hslot_ne_nm j rj hja hsj
      simp only [cs', hne_id, ↓reduceIte]
      exact hrec j rj hsj
  exact TcpLayerTopRowsInvPlus.arriveOblRecords_of_done harr hRel' hStep hAt hOT

/-! ## Case 2b: Matched `TooBig` `path_mtu` lowering `congestion.mss` on an established row -/

theorem arrive_icmp_path_mtu_cong {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s s' : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now eff : U64) (p : U8) (e : fictionet_interface_datagrams.Errored (Slice U8))
    (at_ : Usize) (row : conn.Conn Bf Rn) (pmss smss cmss : U64) (ow : Bool)
    (v6 : Bool) (msg : fictionet_interface_datagrams.IcmpMessage)
    (hRel : TcpTopRel mem laws config key s l h)
    (heff : eff.val = max s.clock.val now.val)
    (harr : (tcpTakes mem).arrive s now (.Upward (.Error p e)) = ok (.Done, s'))
    (hslot : SlotSome mem s at_ row)
    (hft : HasFourTuple row.state)
    (hnot_ss : row.state ≠ .SynSent) (hnot_sr : row.state ≠ .SynReceived)
    (huna_ne_iss : row.send.una ≠ row.send.iss)
    (hproto6 : (tcpErroredOf e).protocol = 6)
    (hqpair : icmpQuotedPair (tcpErroredOf e) = some (endsToPair row.ends))
    (hv6_eq : v6 = (tcpErroredOf e).ipv6)
    (hkind_eq : msg.kind.val = (tcpErroredOf e).type)
    (hcode_eq : msg.code.val = (tcpErroredOf e).code)
    (htb : (v6 = true ∧ msg.kind.val = 2) ∨ (v6 = false ∧ msg.kind.val = 3 ∧ msg.code.val = 4))
    (hsm : smss.val ≤ row.agreed.send_mss.val)
    (hcm : cmss.val ≤ row.congestion.mss.val)
    (hsm_cm : row.agreed.send_mss.val ≤ row.congestion.mss.val → smss.val ≤ cmss.val)
    (how : row.owes = true → ow = true)
    (_hrec_or_dup : row.congestion.recovery = .Fast ∨ row.congestion.duplicate_acks.val < 3)
    (hpath : ∀ inc, RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ row) row inc →
      ∀ net, network inc.pair = some net →
      (tcpErroredOf e).pathMtuFeedback inc.agreed inc.proto
          (pathLimit ((tcpLocalConfigOf config.receive_bytes key).pathVersion
            (if (tcpErroredOf e).ipv6 then .v6 else .v4)) inc.proto) = none ∧
        cmss.val ≤ smssCap (tcpLocalConfigOf config.receive_bytes key) net inc.agreed (entries inc.log))
    (hrow' :
      s'.owed = s.owed ∧ s'.owed_start = s.owed_start ∧ s'.owed_len = s.owed_len ∧
      s'.key = s.key ∧ s'.turn = s.turn ∧ s'.prepared = s.prepared ∧ s'.built = s.built ∧
      (s'.reports_owed = true ∨ s'.reports_owed = s.reports_owed) ∧
      s'.advice_owed = s.advice_owed ∧
      s'.deferred_mask = s.deferred_mask ∧
      s'.deferred_at = s.deferred_at ∧ s'.clock = eff ∧
      mem.fictionet_corelayerRowsSelf_RowsConnInst.count s'.rows =
        mem.fictionet_corelayerRowsSelf_RowsConnInst.count s.rows ∧
      ∀ j, mem.fictionet_corelayerRowsSelf_RowsConnInst.row s'.rows j =
        if j = at_ then ok (some
          { row with
            owes := ow,
            incarnation.agreed := { row.agreed with send_mss := smss },
            incarnation.congestion := { row.congestion with mss := cmss },
            incarnation.send_cold := { row.send_cold with path_mss := pmss } })
        else mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows j) :
    ArriveObl mem laws config key s l h now (.Upward (.Error p e)) := by
  let row' : conn.Conn Bf Rn :=
    { row with
      owes := ow,
      incarnation.agreed := { row.agreed with send_mss := smss },
      incarnation.congestion := { row.congestion with mss := cmss },
      incarnation.send_cold := { row.send_cold with path_mss := pmss } }
  obtain ⟨hf_o, hf_os, hf_ol, hf_k, hf_t, hf_p, hf_b, hf_ro, hf_ao, hf_dm, hf_da, hf_clk, hcnt_eq, hrow_eq⟩ := hrow'
  let r := tcpHostForm config.receive_bytes key
  let t := r.clock l now
  let ie : IcmpError Msg := tcpErroredOf e
  let nm : Nat := slotRecordId at_ row
  let xs : List LayerEv := [.below (.Upward (.Error p e))]
  have hclk_le : s.clock.val ≤ eff.val := by rw [heff]; exact Nat.le_max_left _ _
  have ht_eq_eff : t = eff.val := by rw [heff, hRel.clock_inv.clock_eq]; exact Nat.max_comm _ _
  have hle_lat : r.latest l ≤ t := Nat.le_max_right now.val (r.latest l)
  obtain ⟨cs, hreads, hrows, hnb, hdue⟩ := hRel.witness
  have hwf_i := hrows.slot_wf at_ row hslot
  have hf_i := hwf_i.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hft
  obtain ⟨inc, hinc_last, hrm, hgen_pos⟩ := hf_i.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hne_cl : row.state ≠ .Closed := by intro hcl; rw [hcl] at hft; exact hft
  have hest_inc : established inc.agreed inc.proto = true := by
    have hiss_lt_una : row.send.iss.val < row.send.una.val := by
      have h1 := hf_i.2.1
      have hne : row.send.una.val ≠ row.send.iss.val := fun hv => huna_ne_iss (UScalar.eq_of_val_eq hv)
      omega
    have hiss_lt_max : row.send.iss.val < row.send.max.val := by
      have h2 := hf_i.2.2.1; have h3 := hf_i.2.2.2.1; omega
    have hsa_t : (sndState inc.agreed inc.proto).synAcked = true := by
      have h0 := (hrm.snd_sync hft hiss_lt_max).2.2.2.1
      simpa [hiss_lt_una] using h0
    have hph := hrm.phase_eq
    have hst_est : rowPhase row = .synchronized := by
      cases hst : row.state <;> rw [hst] at hft hnot_ss hnot_sr
      · exact False.elim hft
      · exact False.elim hft
      · exact absurd rfl hnot_ss
      · exact absurd rfl hnot_sr
      all_goals (unfold rowPhase; rw [hst])
    rw [hst_est] at hph
    unfold phase at hph
    split at hph
    · rename_i hor
      rcases (Bool.or_eq_true _ _).mp hor with hest | hpf
      · exact hest
      · have hps : (peerSyn inc.proto).isSome = true := ((Bool.and_eq_true _ _).mp hpf).1
        unfold established; rw [hps, hsa_t]; rfl
    · split at hph
      · cases hph
      · split at hph <;> cases hph
  obtain ⟨⟨pc, hpc_now, hpc_cwnd, hpc_ssth, hpc_smss⟩, hsm_le_cm, _⟩ := hrm.cong_sync hft hest_inc
  let cv : CongestionVars := { pc with smss := cmss.val }
  have hcs_split : ∃ init, cs nm = init ++ [inc] := by
    cases hcs : cs nm with
    | nil => rw [hcs] at hinc_last; cases hinc_last
    | cons a rest =>
      rw [hcs] at hinc_last
      have hne : a :: rest ≠ [] := by simp
      have hgl : (a :: rest).getLast hne = inc := by
        rw [List.getLast?_eq_getLast_of_ne_nil hne] at hinc_last; exact Option.some.inj hinc_last
      exact ⟨(a :: rest).dropLast, by rw [← hgl, List.dropLast_append_getLast hne]⟩
  obtain ⟨init, hcs_nm⟩ := hcs_split
  let x1 : Tagged Msg := ⟨some inc.pair, none, .entry (.icmp t ie)⟩
  let x2 : Tagged Msg := ⟨none, none, .entry (.congestion t cv)⟩
  let ev1 : CallsEv Msg := .host (.conn nm x1)
  let ev2 : CallsEv Msg := .host (.conn nm x2)
  let es : List (CallsEv Msg) := [ev1, ev2]
  let inc' : Inc Msg := { inc with own := inc.own ++ [x1.ev, x2.ev] }
  let cs' : Nat → List (Inc Msg) := fun n => if n = nm then init ++ [inc'] else cs n
  have hthl : toHostLog (l ++ es) = toHostLog l ++ [.conn nm x1, .conn nm x2] := by
    rw [toHostLog_append]; rfl
  have hinc'_ent : entries inc'.log = entries inc.log ++ [.icmp t ie, .congestion t cv] := by
    show entries (inc.carried ++ (inc.own ++ [.entry (.icmp t ie), .entry (.congestion t cv)])) = _
    rw [← List.append_assoc, entries_append2_icmp_cong]; rfl
  have hinc'_proto : inc'.proto = inc.proto := by
    show proj (entries inc'.log) = proj (entries inc.log)
    rw [hinc'_ent, proj_append2_icmp_cong]
  have hinc_mem : inc ∈ cs nm := by rw [hcs_nm]; simp
  have hrec_nm := hreads.1 nm hrm.in_names
  obtain ⟨net, hnet, hev_ok, htrace⟩ := hrec_nm.2.2.2.2.2.2.2.2 inc hinc_mem
  have hht_le : ∀ a ∈ toHostLog l, ∀ ta, a.time = some ta → ta ≤ t := fun a ha ta hta =>
    Nat.le_trans (hRel.clock_inv.host_time_le a ha ta hta) (by rw [ht_eq_eff]; exact hclk_le)
  have hent_le : ∀ x ∈ entries inc.log, x.time ≤ t :=
    inc_entries_time_le hreads hrm.in_names hinc_mem hht_le
  have hnq_ie : ie.sourceQuench = false := by
    unfold IcmpError.sourceQuench
    rw [← hv6_eq, ← hkind_eq]
    rcases htb with ⟨hv6, hk⟩ | ⟨hv6, hk, _⟩ <;> simp [hv6, hk]
  have hns_ie : ie.soft = false := by
    unfold IcmpError.soft
    rw [← hv6_eq, ← hkind_eq, ← hcode_eq]
    rcases htb with ⟨hv6, hk⟩ | ⟨hv6, hk, hc⟩
    · simp [hv6, hk]
    · simp [hv6, hk, hc]
  obtain ⟨hfeedback, hcap⟩ := hpath inc hrm net hnet
  have hsmss_le : cmss.val ≤ pc.smss := by
    have : cmss.val ≤ row.congestion.mss.val := hcm
    omega
  have pmtu : IcmpPathMtuOk (tcpLocalConfigOf config.receive_bytes key) inc.agreed
      (entries inc.log ++ [.icmp t ie, .congestion t cv]) := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      _, _, _, _, _, _, _, ⟨_, oldPmtu⟩, _⟩ := htrace
    apply icmpPathMtuOk_append_icmp oldPmtu t ie [.congestion t cv]
    · intro i ti err; cases i <;> simp
    · dsimp only
      rw [show proj (entries inc.log) = inc.proto from rfl, hfeedback]
      intro t' limit h; cases h
  obtain ⟨htrace', hno'⟩ := endpointTraceUntimed_and_noPending_snoc_icmp_congestion
    (tcpLocalConfigOf config.receive_bytes) key net 0 tcpEndpointConfig
    inc.agreed (entries inc.log) inc.start.isReopened t ie pc cmss.val
    htrace hrm.no_pending_obl hent_le hpc_now hnq_ie hns_ie
    (by rw [smssCap_snoc_icmp]; exact hcap) hsmss_le pmtu
  have hinc'_ok : inc'.Ok (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig := by
    refine ⟨net, hnet, fun z hz => ?_, by rw [hinc'_ent]; exact htrace'⟩
    rw [List.mem_append, List.mem_cons, List.mem_singleton] at hz
    rcases hz with h0 | rfl | rfl
    · exact hev_ok z h0
    · trivial
    · trivial
  have hreop' : IncReopens (tcpLocalConfigOf config.receive_bytes) key 0 (init ++ [inc']) := by
    have h0 := hrec_nm.2.2.2.1; rw [hcs_nm] at h0
    exact incReopens_append2_same_proto init inc x1.ev x2.ev hinc'_proto h0
  have hpair_eq : endsToPair row.ends = inc.pair := hrm.pair_eq hft
  have hrec_tcb : recordAt cs (toHostLog l) nm = ⟨[inc.pair], []⟩ := by
    rw [← hpair_eq]; exact recordAt_tcb hreads hrows hslot hft
  have hev1 : EvOk cs (toHostLog l) (.conn nm x1) := by
    refine ⟨inc.pair, hproto6, by rw [← hpair_eq]; exact hqpair, ?_, fun _ hq => Option.some.inj hq.symm⟩
    unfold Holds; rw [hrec_tcb]
  have htot : (subLog nm (toHostLog l)).length = totalOwn (init ++ [inc]) := by
    have hfl := congrArg List.length hrec_nm.2.2.2.2.2.1; rw [hcs_nm] at hfl; simpa [totalOwn] using hfl
  have hstate_same : ∀ d, (d = 1 ∨ d = 2) →
      stateOf (init ++ [inc']) ((subLog nm (toHostLog l)).length + d) (awaitsAt nm (toHostLog l)) =
        recordAt cs (toHostLog l) nm := by
    intro d hd
    unfold recordAt stateOf
    rw [hcs_nm]
    have hge_init : totalOwn init ≤ (subLog nm (toHostLog l)).length := by rw [htot, totalOwn_append]; omega
    rw [current_append_right init [inc'] (by simp) (by omega),
        current_append_right init [inc] (by simp) hge_init]
    have hsub : (subLog nm (toHostLog l)).length - totalOwn init = inc.own.length := by
      rw [htot, totalOwn_append, totalOwn_cons, totalOwn_nil]; omega
    have hsub_d : (subLog nm (toHostLog l)).length + d - totalOwn init = inc.own.length + d := by omega
    simp only [current, hsub, hsub_d, inc', List.take_length]
    rcases hd with rfl | rfl
    · have htk : (inc.own ++ [x1.ev, x2.ev]).take (inc.own.length + 1) = inc.own ++ [x1.ev] := by
        rw [List.take_append]; simp
      rw [htk]
      have hp1 : proj (entries (inc.carried ++ (inc.own ++ [x1.ev]))) = proj (entries (inc.carried ++ inc.own)) := by
        rw [← List.append_assoc, TcpLayerTopRecoverable.entries_append]
        simp [entries, proj, x1, Entry.event?]
      have hl1 : HostForm.listens (inc.carried ++ (inc.own ++ [x1.ev])) = HostForm.listens (inc.carried ++ inc.own) := by
        unfold HostForm.listens
        rw [← List.append_assoc, TcpLayerTopRecoverable.entries_append]
        simp [entries, x1, lastCall]
      have ha1 : activeOpen (inc.carried ++ (inc.own ++ [x1.ev])) = activeOpen (inc.carried ++ inc.own) := by
        unfold activeOpen
        rw [← List.append_assoc, TcpLayerTopRecoverable.entries_append]
        simp [entries, x1, lastCall]
      simp [hp1, hl1, ha1]
    · have htk : (inc.own ++ [x1.ev, x2.ev]).take (inc.own.length + 2) = inc.own ++ [x1.ev, x2.ev] :=
        List.take_of_length_le (by simp)
      rw [htk]
      have hl2 : HostForm.listens (inc.carried ++ (inc.own ++ [x1.ev, x2.ev])) = HostForm.listens (inc.carried ++ inc.own) := by
        rw [← List.append_assoc]; exact listens_append2_icmp_cong _ t ie cv
      have ha2 : activeOpen (inc.carried ++ (inc.own ++ [x1.ev, x2.ev])) = activeOpen (inc.carried ++ inc.own) := by
        unfold activeOpen
        rw [← List.append_assoc, entries_append2_icmp_cong, lastCall_append2_icmp_cong]
      have hp2 : proj (entries (inc.carried ++ (inc.own ++ [x1.ev, x2.ev]))) = proj (entries (inc.carried ++ inc.own)) := hinc'_proto
      simp [hp2, hl2, ha2]
  have hreads' : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig
      (toHostLog (l ++ es)) cs' := by
    rw [hthl]
    exact hostReads_append2_existing_conn hreads nm x1 x2 init inc hrm.in_names hcs_nm
      (fun hend => by rw [hinc'_proto, hrm.not_ended] at hend; cases hend)
      hreop'
      (by unfold TagOk Fits; refine ⟨fun _ hq => Option.some.inj hq.symm, fun _ => rfl,
            fun _ _ _ h => by simp [x1, Ev.ends] at h, by simp [x1, OpensOk, Ev.openCall]⟩)
      (by unfold TagOk Fits; refine ⟨fun _ h => by simp [x2] at h, fun h => by simp [x2, Ev.addressed] at h,
            fun _ _ _ h => by simp [x2, Ev.ends] at h, by simp [x2, OpensOk, Ev.openCall]⟩)
      hinc'_ok hev1 (fun _ _ => trivial) rfl rfl
      (fun a ha ta tb hta htb => by
        simp only [x1, Ev.time, Entry.time, Option.some.injEq] at htb; subst htb; exact hht_le a ha ta hta)
      (fun a ha ta tb hta htb => by
        simp only [x2, Ev.time, Entry.time, Option.some.injEq] at htb; subst htb; exact hht_le a ha ta hta)
      (fun t1 t2 ht1 ht2 => by
        simp only [x1, x2, Ev.time, Entry.time, Option.some.injEq] at ht1 ht2; omega)
      (fun nm' p' hne hp => by
        rw [hstate_same 1 (Or.inl rfl)] at hp
        have hu := hreads.2.2.2.1 (toHostLog l).length nm nm' p' (Ne.symm hne)
        simpa using hu (by simpa using hp))
      (fun nm' p' hne hp => by
        rw [hstate_same 2 (Or.inr rfl)] at hp
        have hu := hreads.2.2.2.1 (toHostLog l).length nm nm' p' (Ne.symm hne)
        simpa using hu (by simpa using hp))
  have hlat_eq : r.latest (l ++ es) = t := latest_append_const l es now (by simp [es]) (by
    intro e0 he0; simp only [es, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at he0
    rcases he0 with rfl | rfl <;> rfl)
  have hnd' : NonDecreasing (l ++ es) := nonDecreasing_append2 hRel.clock_inv.non_decreasing rfl rfl hle_lat
  have howed_eq : owedState (l ++ es) = owedState l := by
    unfold owedState; rw [owedFrom_append]; cases owedFrom OwedState.empty l <;> rfl
  have hrep_eq : pendingReports (l ++ es) = pendingReports l := by
    unfold pendingReports; rw [pendingReportsFrom_append]; cases pendingReportsFrom [] l <;> rfl
  have hKept' : Kept r tcpReading (l ++ es) (h ++ xs) := by
    refine ⟨⟨⟨cs', hreads'⟩, by rw [howed_eq]; exact hRel.kept.allowed.2.1,
      by rw [hrep_eq]; exact hRel.kept.allowed.2.2.1, hnd',
      unmatchedIcmpOk_append hRel.kept.allowed.2.2.2.2.1 (by simp [es, ev1, ev2]),
      hostChallengeThrottleOk_without_host_limit rfl⟩, ?_, ?_, ?_, ?_⟩
    · rw [List.flatMap_append, hRel.kept.below, tookBelow_append, List.nil_append]
      simp [r, tcpHostForm, HostCalls.form, es, ev1, ev2, x1, x2, xs, ie, CallsEv.below, HostEv.below,
        Tagged.below, TcpProtoSpec.Ev.below, hostBelowToCalls, tookBelow, tcpReading]
    · rw [List.flatMap_append, hRel.kept.above, tookAbove_append, List.nil_append]
      simp [r, tcpHostForm, HostCalls.form, es, ev1, ev2, x1, x2, xs, CallsEv.above, HostEv.above,
        Tagged.above, TcpProtoSpec.Ev.above, tookAbove]
    · change List.Forall₂ tcpReading.up (ups (h ++ xs)) ((l ++ es).flatMap CallsEv.up)
      rw [ups_append, List.flatMap_append]
      exact forall₂_append hRel.kept.up (by
        simp [es, ev1, ev2, x1, x2, xs, ups, Calls.Ev.asUp, CallsEv.up, HostEv.up, Tagged.up,
          TcpProtoSpec.Ev.up, TcpProtoSpec.Ev.isOpen])
    · change List.Forall₂ tcpReading.down (downs (h ++ xs)) ((l ++ es).flatMap CallsEv.down)
      rw [downs_append, List.flatMap_append]
      exact forall₂_append hRel.kept.down (by
        simp [es, ev1, ev2, x1, x2, xs, downs, Calls.Ev.asDown, CallsEv.down, HostEv.down, Tagged.down,
          TcpProtoSpec.Ev.down])
  have hslot_cases : ∀ j rj, SlotSome mem s' j rj ↔
      (at_ = j ∧ row' = rj) ∨ (j ≠ at_ ∧ SlotSome mem s j rj) := by
    intro j rj; constructor
    · rintro ⟨n, hn, hj, hr⟩
      rw [hcnt_eq] at hn; rw [hrow_eq j] at hr
      by_cases hja : j = at_
      · subst j; simp only [↓reduceIte] at hr; exact Or.inl ⟨rfl, Option.some.inj (ok_inj hr)⟩
      · simp only [hja, ↓reduceIte] at hr; exact Or.inr ⟨hja, n, hn, hj, hr⟩
    · rintro (⟨rfl, rfl⟩ | ⟨hne, n, hn, hj, hr⟩)
      · obtain ⟨n, hn, ha, _⟩ := hslot; exact ⟨n, hcnt_eq.trans hn, ha, by rw [hrow_eq at_]; simp [row']⟩
      · exact ⟨n, hcnt_eq.trans hn, hj, by rw [hrow_eq j]; simp [hne, hr]⟩
  have hslot_ne_nm : ∀ j rj, j ≠ at_ → SlotSome mem s j rj → slotRecordId j rj ≠ nm := fun j rj hja _ heq =>
    hja (congrArg fictionet_interface_streams.tcp.TcpName.row (tcpNameId_inj heq))
  have hnames_eq : names (toHostLog (l ++ es)) = names (toHostLog l) ++ [nm, nm] := by
    rw [hthl, TcpLayerTopHandshakeHostLog.names_append]; rfl
  have hnames_iff : ∀ n, n ∈ names (toHostLog (l ++ es)) ↔ n ∈ names (toHostLog l) := fun n => by
    rw [hnames_eq, List.mem_append, List.mem_cons, List.mem_singleton]
    exact ⟨fun h0 => h0.elim id (fun h1 => h1.elim (· ▸ hrm.in_names) (· ▸ hrm.in_names)), Or.inl⟩
  have haw_eq : ∀ n, awaitsAt n (toHostLog (l ++ es)) = awaitsAt n (toHostLog l) := fun n => by
    have hsp : toHostLog l ++ [HostEv.conn nm x1, HostEv.conn nm x2] =
        (toHostLog l ++ [HostEv.conn nm x1]) ++ [HostEv.conn nm x2] := by simp
    rw [hthl, hsp]
    by_cases hnn : n = nm
    · subst n; rw [awaitsAt_snoc_non_open _ _ x2 rfl, awaitsAt_snoc_non_open _ _ x1 rfl]
    · rw [awaitsAt_snoc_ne (Ne.symm hnn), awaitsAt_snoc_ne (Ne.symm hnn)]
  have hsub_ne : ∀ n, n ≠ nm → subLog n (toHostLog (l ++ es)) = subLog n (toHostLog l) := fun n hne => by
    rw [hthl, TcpLayerTopHandshakeHostLog.subLog_append]; simp [subLog, Ne.symm hne]
  have hrep_owed_imp : s'.reports_owed = false → s.reports_owed = false := fun hf => by
    rcases hf_ro with ht | heq
    · rw [ht] at hf; cases hf
    · rwa [← heq]
  have hrep_owed_true : s.reports_owed = true → s'.reports_owed = true := fun ht => by
    rcases hf_ro with h | heq
    · exact h
    · rw [heq]; exact ht
  have hrm' : RowMatchesInc (bufLaw laws) (runsLaw laws) (l ++ es) nm row' inc' :=
    { hrm with
      crossing_offers := by rw [hinc'_proto]; exact hrm.crossing_offers
      syn_recv_crossing_offer := by rw [hinc'_proto]; exact hrm.syn_recv_crossing_offer
      path_room := by rw [hinc'_proto]; exact hrm.path_room
      in_names := (hnames_iff nm).mpr hrm.in_names
      settings_reads := by
        rw [hinc'_ent]
        exact settingsReads_of_append (by simp [Entry.setting]) rfl hrm.settings_reads
      not_ended := by rw [hinc'_proto]; exact hrm.not_ended
      not_awaiting_rst := by rw [hinc'_proto]; exact hrm.not_awaiting_rst
      not_pending_abort := by rw [hinc'_proto]; exact hrm.not_pending_abort
      no_abort_call := by rw [hinc'_ent, any_abortCall_append2_icmp_cong]; exact hrm.no_abort_call
      no_owed_rst := by rw [hinc'_proto]; exact hrm.no_owed_rst
      no_pending_obl := by rw [hinc'_ent]; exact hno'
      sent_le_now := by rw [hinc'_proto]; exact hrm.sent_le_now
      phase_eq := by rw [hinc'_proto]; exact hrm.phase_eq
      listening_eq := by rw [hinc'_ent, listening_append2_icmp_cong]; exact hrm.listening_eq
      listen_sync := fun hlis => by rw [hlis] at hft; exact False.elim hft
      syn_sent_syns := fun hss => absurd hss hnot_ss
      syn_recv_passive := fun hsr => absurd hsr hnot_sr
      syn_recv_listen_carried := fun hsr => absurd hsr hnot_sr
      agreed_scaling_sync := fun hft0 hns => by rw [hinc'_proto]; exact hrm.agreed_scaling_sync hft0 hns
      agreed_sack_sync := fun hft0 hns htw => by rw [hinc'_proto]; exact hrm.agreed_sack_sync hft0 hns htw
      repair_sack_sync := hrm.repair_sack_sync
      live_sync := fun hft0 => by
        obtain ⟨a1, a2⟩ := hrm.live_sync hft0
        exact ⟨by rw [hinc'_ent, connectionLive_append2_icmp_cong]; exact a1,
               fun hss => absurd hss hnot_ss⟩
      state_sync := fun hft0 => by rw [hinc'_proto]; exact hrm.state_sync hft0
      fin_called_iff := fun hft0 => by rw [hinc'_ent, any_closeCall_append2_icmp_cong]; exact hrm.fin_called_iff hft0
      fin_sent_iff := fun hft0 => by rw [hinc'_proto]; exact hrm.fin_sent_iff hft0
      snd_sync := fun hft0 hlt => by rw [hinc'_proto]; exact hrm.snd_sync hft0 hlt
      unsent_syn_no_syns := fun hft0 heq => by rw [hinc'_proto]; exact hrm.unsent_syn_no_syns hft0 heq
      rcv_sync := fun hft0 hns => by rw [hinc'_proto]; exact hrm.rcv_sync hft0 hns
      rx_ack_window_sync := fun hft0 => by rw [hinc'_proto]; exact hrm.rx_ack_window_sync hft0
      early_above_next := fun hft0 => hrm.early_above_next hft0
      rx_urgent_sync := fun hft0 hns hnf => by
        rw [hinc'_proto, hinc'_ent, receivedStream_append2_icmp_cong]; exact hrm.rx_urgent_sync hft0 hns hnf
      rx_urgent_floor := fun hft0 hns hnf => by
        rw [hinc'_proto, hinc'_ent, receivedStream_append2_icmp_cong]; exact hrm.rx_urgent_floor hft0 hns hnf
      agreed_sync := fun hft0 hns => by
        rw [hinc'_proto]
        obtain ⟨a1, a2, a3, a4, a5, a6⟩ := hrm.agreed_sync hft0 hns
        exact ⟨Nat.le_trans hsm a1, a2, a3, a4, a5, a6⟩
      our_syns_ws := by rw [hinc'_proto]; exact hrm.our_syns_ws
      ts_sync := fun hft0 hon => by rw [hinc'_proto]; exact hrm.ts_sync hft0 hon
      settings_sync := by
        rw [hinc'_ent]
        have hlc : ∀ {α : Type} (p : UserCall → Option α),
            lastCall (entries inc.log ++ [.icmp t ie, .congestion t cv]) p = lastCall (entries inc.log) p :=
          fun p => lastCall_append2_icmp_cong (entries inc.log) t ie cv p
        simpa [row', nagleOn, cubicOn, r2Now, userTimeoutNow, keepAliveNow, reportsOn, diffservNow,
          ttlNow, openedPassively, hlc] using hrm.settings_sync
      cubic_sync := fun four notTimeWait active => by
        rw [show inc'.agreed = inc.agreed from rfl, hinc'_proto, hinc'_ent]
        rw [show entries inc.log ++ [Entry.icmp t ie, Entry.congestion t cv] =
          (entries inc.log ++ [Entry.icmp t ie]) ++ [Entry.congestion t cv] from
          (List.append_assoc (entries inc.log) [Entry.icmp t ie] [Entry.congestion t cv]).symm]
        have bound : cubicCaBounds inc.agreed
            ((entries inc.log ++ [Entry.icmp t ie]) ++ [Entry.congestion t cv]) =
            cubicCaBounds inc.agreed (entries inc.log ++ [Entry.icmp t ie]) := by
          unfold cubicCaBounds
          rw [TcpLayerUser.prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil,
            congestionNow_snoc_icmp, hpc_now]
          simp [cv]
        rw [bound]
        rw [cubicCaBounds_snoc_quiet _ _ (.icmp t ie)
          (fun _ _ eq => by cases eq) (fun _ _ eq => by cases eq) (fun _ eq => by cases eq)]
        exact hrm.cubic_sync four notTimeWait active
      cong_sync := fun hft0 hest => by
        rw [hinc'_proto] at hest
        have previous := hrm.cong_sync hft0 hest
        unfold rowCongestionHistory rowPreviousLoss rowAvoidanceHistory at previous ⊢
        obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14⟩ := previous
        have hcong_tk1 : congestionNow ((entries inc.log ++ [Entry.icmp t ie, Entry.congestion t cv]).take
            ((entries inc.log).length + 1)) = some pc := by
          have htk : (entries inc.log ++ [Entry.icmp t ie, Entry.congestion t cv]).take
              ((entries inc.log).length + 1) = entries inc.log ++ [.icmp t ie] := by
            rw [List.take_append]; simp
          rw [htk]; unfold congestionNow; rw [List.reverse_append, List.filterMap_append]; exact hpc_now
        have hrep := rowRepairHistory_append (c' := row') (inc' := inc') [.icmp t ie, .congestion t cv]
          c14 hinc'_ent rfl (Nat.le_refl _) (Nat.le_refl _) (Or.inl rfl) (Nat.le_refl _) (Nat.le_refl _) id
          (fun j x m hj => by
            match j with
            | 0 => simp at hj
            | 1 => simp at hj
            | _ + 2 => simp at hj)
          (fun j t' cv' pc' hj hpc' => by
            match j with
            | 0 => simp at hj
            | 1 =>
              simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
                Entry.congestion.injEq] at hj
              obtain ⟨-, rfl⟩ := hj
              rw [hcong_tk1] at hpc'
              cases hpc'
              exact Nat.le_refl _
            | _ + 2 => simp at hj)
        refine ⟨⟨cv, by rw [hinc'_ent, congestionNow_append2_icmp_cong], hpc_cwnd, hpc_ssth, rfl⟩,
          hsm_cm c2, Nat.le_trans hcm c3,
          by rw [hinc'_ent, dupAcks_append2_icmp_cong]; exact c4,
          by rw [hinc'_ent, dupAcks_append2_icmp_cong]; exact c5,
          by rw [hinc'_ent, inRecovery_append2_icmp_cong, lossEpisode_append2_icmp_cong]; exact c6,
          by rw [hinc'_ent, inRecovery_append2_icmp_cong, lossEpisode_append2_icmp_cong]; exact c7,
          fun ep hep => by
            rw [hinc'_ent, lossEpisode_append2_icmp_cong] at hep
            obtain ⟨e1, e2, e3, e4, e5, e6, e7⟩ := c8 ep hep
            rw [hinc'_ent]
            exact ⟨e1, e2, e3, e4, e5, round_part_append (es := [Entry.icmp t ie, Entry.congestion t cv])
              (fun e he s n h => by subst h; simp at he)
              e6 e7 (Nat.le_refl _) rfl rfl (Nat.le_refl _)⟩,
          by rw [hinc'_ent, rtoRecoveryPoint_append2_icmp_cong]; exact c9,
          by rw [hinc'_proto]; exact c10,
          by rw [hinc'_proto]; exact c11,
          by rw [hinc'_ent, lossEpisode_append2_icmp_cong]; exact c12,
          fun i0 s0 n0 hi0 hget hss y hy1 hy2 hocc => ?_, hrep⟩
        rw [hinc'_ent] at hi0 hget hss ⊢
        have hi0_lt : i0 < (entries inc.log).length :=
          lt_of_getElem?_append2_ne hget (by intro h0; cases h0) (by intro h0; cases h0)
        rw [getElem?_append2_lt hi0_lt] at hget
        rw [take_append2_le _ _ _ (by omega)] at hss
        have hres := c13 i0 s0 n0 hi0_lt hget hss y hy1 hy2 hocc
        have hcong_tk : congestionNow ((entries inc.log ++ [Entry.icmp t ie, Entry.congestion t cv]).take ((entries inc.log).length + 1)) = some pc := by
          have htk : (entries inc.log ++ [Entry.icmp t ie, Entry.congestion t cv]).take ((entries inc.log).length + 1) =
              entries inc.log ++ [.icmp t ie] := by rw [List.take_append]; simp
          rw [htk]; unfold congestionNow; rw [List.reverse_append, List.filterMap_append]; exact hpc_now
        have hsum_eq :
            (((List.range (entries inc.log ++ [Entry.icmp t ie, Entry.congestion t cv]).length).filter
                (fun k => i0 < k ∧ k ≤ (entries inc.log ++ [Entry.icmp t ie, Entry.congestion t cv]).length - 1)).map
              fun k => match (entries inc.log ++ [Entry.icmp t ie, Entry.congestion t cv])[k]?,
                  congestionNow ((entries inc.log ++ [Entry.icmp t ie, Entry.congestion t cv]).take k) with
                | some (.congestion _ c), some pc0 =>
                  if cubicOn ((entries inc.log ++ [Entry.icmp t ie, Entry.congestion t cv]).take k) = false ∧
                     pc0.ssthresh ≤ pc0.cwnd ∧
                     caGrowth inc.agreed ((entries inc.log ++ [Entry.icmp t ie, Entry.congestion t cv]).take k) = true
                  then c.cwnd - pc0.cwnd else 0
                | _, _ => 0).sum =
            (((List.range (entries inc.log).length).filter (fun k => i0 < k ∧ k ≤ (entries inc.log).length - 1)).map
              fun k => match (entries inc.log)[k]?, congestionNow ((entries inc.log).take k) with
                | some (.congestion _ c), some pc0 =>
                  if cubicOn ((entries inc.log).take k) = false ∧ pc0.ssthresh ≤ pc0.cwnd ∧
                     caGrowth inc.agreed ((entries inc.log).take k) = true
                  then c.cwnd - pc0.cwnd else 0
                | _, _ => 0).sum := by
          apply sum_range_append2 (entries inc.log) (.icmp t ie) (.congestion t cv) i0 hi0_lt
          · simp [getElem?_append2_eq1]
          · simp [getElem?_append2_eq2, hcong_tk, cv]
          · intro k hk; rw [getElem?_append2_lt hk, take_append2_le _ _ _ (by omega)]
        dsimp only [inc', row'] at hres ⊢
        refine ⟨fun h => hsum_eq.trans (hres.1 h), fun h => ?_⟩
        exact Nat.le_trans (Nat.le_of_eq hsum_eq)
          (Nat.le_trans (hres.2 h) (maxSmss_append2_icmp_cong_ge (entries inc.log) t ie cv i0 hi0_lt))
      ecn_sync := fun hft0 => by
        obtain ⟨e1, e2, e3, e4, e5, e6, e7, e9, e10⟩ := hrm.ecn_sync hft0
        refine ⟨by rw [hinc'_proto]; exact e1, by rw [hinc'_proto]; exact e2,
          by rw [hinc'_proto]; exact e3, by rw [hinc'_proto]; exact e4,
          by rw [hinc'_proto]; exact e5, by rw [hinc'_proto]; exact e6,
          by rw [hinc'_ent, reducedThisWindow_append2_icmp_cong _ _ _ _ _ _ hpc_now]; exact e7,
          fun hntw i0 x0 m0 hi0 hact hece hmay hnr c0 hc0 hcle hnt => ?_,
          by
            rw [hinc'_ent, hinc'_proto, TcpLayerTopInv.MarkerCovers,
              lastReductionOffset_append2_icmp_cong _ _ _ _ _ _ hpc_now,
              sentNew_append2_icmp_cong]
            exact e10⟩
        rw [hinc'_ent] at hi0 hmay hnr hc0 hnt ⊢
        have hi0_lt : i0 < (entries inc.log).length :=
          lt_of_getElem?_append2_ne hi0 (by intro h0; cases h0) (by intro h0; cases h0)
        rw [getElem?_append2_lt hi0_lt] at hi0
        rw [take_append2_le _ _ _ (by omega)] at hmay hnr hc0
        rw [rtoAtReaction_append2_icmp _ _ _ _ _ _ i0 hi0_lt]
        exact e9 hntw i0 x0 m0 hi0 hact hece hmay hnr c0 hc0 hcle
          (fun j hij hj e' he' => hnt j hij (by simp; omega) e' (by rwa [getElem?_append2_lt hj]))
      owed_sync := fun hft0 => by rw [hinc'_proto]; exact hrm.owed_sync hft0
      syn_ack_peer_sync := fun hft0 hsr huna => by rw [hinc'_proto]; exact hrm.syn_ack_peer_sync hft0 hsr huna
      ecn_setup_syn_ack := fun hft0 hecn huna => by rw [hinc'_proto]; exact hrm.ecn_setup_syn_ack hft0 hecn huna
      urgent_sync := fun hft0 => by
        rw [hinc'_proto, hinc'_ent, urgentEndOffset_append2_icmp_cong]; exact hrm.urgent_sync hft0
      alive_sync := fun hft0 => by rw [hinc'_proto]; exact hrm.alive_sync hft0
      ack_allowance_sync := fun hft0 hns => by rw [hinc'_proto]; exact hrm.ack_allowance_sync hft0 hns
      retrans_sync := fun hft0 hlt => by
        dsimp only [row'] at hlt
        have hiss_lt : row.send.iss.val < row.send.max.val := by
          have := hf_i.2.1; have h0 : row.send.una.val < row.send.max.val := hlt; omega
        obtain ⟨hiss_eq, huna_eq, hnxt_eq, -, -⟩ := hrm.snd_sync hft hiss_lt
        have hout := outstanding_una_of_snd_sync hiss_eq huna_eq hnxt_eq hlt hf_i.2.2.2.2.2.1
        obtain ⟨r1, r2, r3, r4⟩ := hrm.retrans_sync hft0 hlt
        refine ⟨by rw [hinc'_ent, stalledSince_append2_icmp_cong _ _ _ _ _ _ hout]; exact r1,
          r2,
          fun hw0 => by
            rw [hinc'_ent, TcpLayerTopInv.rtoProbeSince_append2_keep _ _ _ _ _
              ⟨(fun _ _ h => by cases h), (fun _ _ _ h => by cases h), (fun _ _ h => by cases h)⟩
              ⟨(fun _ _ h => by cases h), (fun _ _ _ h => by cases h), (fun _ _ h => by cases h)⟩
              (probeTransmissions_append2_icmp_cong _ _ _ _ _ _ hout)]
            exact r3 hw0,
          fun hr1 hron => by
            rw [hinc'_ent] at hron ⊢
            have hron0 : reportsOn tcpEndpointConfig (entries inc.log) = true := by
              unfold reportsOn settingsNow at hron ⊢
              rwa [Settings.read_append] at hron
            obtain ⟨k, tk, hss, hreach, hget⟩ := r4 hr1 hron0
            have hklt : k < (entries inc.log).length := (List.getElem?_eq_some_iff.mp hget).1
            exact ⟨k, tk, sameStall_append2_icmp_cong _ _ _ _ _ _ _ hss,
              by rw [take_append2_le _ _ _ (by omega)]; exact hreach,
              by rwa [getElem?_append2_lt hklt]⟩⟩
      rto_sync := fun hft0 => by
        rw [hinc'_ent, rtoAfter_append2_icmp_cong]; exact hrm.rto_sync hft0
      retrans_timer_ge_lastSend := fun hft0 hne hlt => by
        rw [hinc'_ent, lastSend_append2_icmp_cong]; exact hrm.retrans_timer_ge_lastSend hft0 hne hlt
      last_send_rto := fun hft0 he y t0 r0 hout hls => by
        rw [hinc'_ent, lastSend_append2_icmp_cong] at hls
        rw [hinc'_ent, rtoAfter_append2_icmp_cong]
        rw [hinc'_proto] at he hout
        exact hrm.last_send_rto hft0 he y t0 r0 hout hls
      karn_sync := fun hft0 => by
        obtain ⟨k1, k2⟩ := hrm.karn_sync hft0
        rw [hinc'_ent]
        refine ⟨fun ha => ?_, fun hoff hnf i0 s0 n0 hi0 hget hss honce y hy1 hy2 hocc => ?_⟩
        · obtain ⟨h1, h2, i0, s0, n0, hi0, hget, hs_at, hss, honce, hocc⟩ := k1 ha
          exact ⟨h1, h2, i0, s0, n0, by simp; omega, by rwa [getElem?_append2_lt hi0], hs_at,
            by rwa [take_append2_le _ _ _ (by omega)],
            (sentOnce_append2_icmp_cong inc.agreed (entries inc.log) t ie cv hi0 s0).mpr honce, hocc⟩
        · have hi0_lt : i0 < (entries inc.log).length :=
            lt_of_getElem?_append2_ne hget (by intro h0; cases h0) (by intro h0; cases h0)
          rw [getElem?_append2_lt hi0_lt] at hget
          rw [take_append2_le _ _ _ (by omega)] at hss
          have honce' := (sentOnce_append2_icmp_cong inc.agreed (entries inc.log) t ie cv hi0_lt s0).mp honce
          rcases k2 hoff hnf i0 s0 n0 hi0_lt hget hss honce' y hy1 hy2 hocc with
            ⟨k0, tk, rk, hik, hklt, hgetk⟩ | ⟨k0, ek, hik, hklt, hgetk, hm⟩
          · exact Or.inl ⟨k0, tk, rk, hik, by simp; omega, by rwa [getElem?_append2_lt hklt]⟩
          · refine Or.inr ⟨k0, ek, hik, by simp; omega, by rwa [getElem?_append2_lt hklt], ?_⟩
            cases ek with
            | lossDetected _ _ | timerExpired _ => exact hm
            | sent z m => rw [take_append2_le _ _ _ (by omega)]; exact hm
            | _ => exact hm
      sent_before := fun hft0 => by rw [hinc'_proto]; exact hrm.sent_before hft0
      written_eq := fun hft0 => by rw [hinc'_ent, written_append2_icmp_cong, sentNew_append2_icmp_cong]; exact hrm.written_eq hft0
      send_buf_bytes := fun hft0 => by rw [hinc'_ent, sendStream_append2_icmp_cong]; exact hrm.send_buf_bytes hft0
      recv_buf_bytes := fun hft0 hns => by rw [hinc'_ent, hinc'_proto, receivedStream_append2_icmp_cong]; exact hrm.recv_buf_bytes hft0 hns
      recv_early_bytes := fun hft0 hns => by rw [hinc'_proto]; exact hrm.recv_early_bytes hft0 hns }
  have hrm_other : ∀ n r0 c0, n ≠ nm → RowMatchesInc (bufLaw laws) (runsLaw laws) l n r0 c0 →
      RowMatchesInc (bufLaw laws) (runsLaw laws) (l ++ es) n r0 c0 := fun n r0 c0 hne hm =>
    { hm with
      in_names := (hnames_iff n).mpr hm.in_names
      listen_sync := fun hl =>
        let ⟨a1, a2, a3, a4, a5, a6⟩ := hm.listen_sync hl
        ⟨a1, a2, a3, by rw [haw_eq]; exact a4, a5, by rw [hsub_ne n hne]; exact a6⟩
      syn_recv_listen_carried := fun hs hp ht => by
        obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := hm.syn_recv_listen_carried hs hp ht
        exact ⟨a1, a2, a3, a4, by rw [haw_eq]; exact a5, a6, a7⟩ }
  have hrm_other_back : ∀ n r0 c0, n ≠ nm → RowMatchesInc (bufLaw laws) (runsLaw laws) (l ++ es) n r0 c0 →
      RowMatchesInc (bufLaw laws) (runsLaw laws) l n r0 c0 := fun n r0 c0 hne hm =>
    { hm with
      in_names := (hnames_iff n).mp hm.in_names
      listen_sync := fun hl =>
        let ⟨a1, a2, a3, a4, a5, a6⟩ := hm.listen_sync hl
        ⟨a1, a2, a3, by rw [haw_eq] at a4; exact a4, a5, by rw [hsub_ne n hne] at a6; exact a6⟩
      syn_recv_listen_carried := fun hs hp ht => by
        obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := hm.syn_recv_listen_carried hs hp ht
        exact ⟨a1, a2, a3, a4, by rw [haw_eq] at a5; exact a5, a6, a7⟩ }
  have hClk' : ClockInv mem laws config.receive_bytes key s' (l ++ es) :=
    { key_eq := hf_k.trans hRel.clock_inv.key_eq, non_decreasing := hnd',
      clock_eq := by rw [hf_clk, hlat_eq, ht_eq_eff],
      host_time_le := fun e0 he0 ta hta => by
        rw [hf_clk]
        rw [hthl, List.mem_append, List.mem_cons, List.mem_singleton] at he0
        rcases he0 with hm | rfl | rfl
        · exact Nat.le_trans (hRel.clock_inv.host_time_le e0 hm ta hta) hclk_le
        · simp only [x1, HostEv.time, Ev.time, Entry.time, Option.some.injEq] at hta; rw [← hta, ht_eq_eff]
        · simp only [x2, HostEv.time, Ev.time, Entry.time, Option.some.injEq] at hta; rw [← hta, ht_eq_eff]
      owed_cap_pos := by rw [hf_o]; exact hRel.clock_inv.owed_cap_pos
      owed_cap_ok := by rw [hf_o]; exact hRel.clock_inv.owed_cap_ok
      owed_len_le := by rw [hf_o, hf_ol]; exact hRel.clock_inv.owed_len_le
      owed_start_lt := by rw [hf_o, hf_os]; exact hRel.clock_inv.owed_start_lt
      turn_bound := fun n hn hp => by rw [hf_t]; exact hRel.clock_inv.turn_bound n (hcnt_eq.symm.trans hn) hp
      deferred_clock := fun hne => by
        rw [hf_da, hf_clk]; exact Nat.le_trans (hRel.clock_inv.deferred_clock (by rwa [← hf_dm])) hclk_le
      row_now_le := fun j rj hsj => by
        rw [hf_clk]
        rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
        · exact Nat.le_trans (hRel.clock_inv.row_now_le at_ row hslot) hclk_le
        · exact Nat.le_trans (hRel.clock_inv.row_now_le j rj hsj) hclk_le
      row_ecn_hold_clock := fun j rj hsj => by
        rw [hf_clk]
        rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
        · exact (hRel.clock_inv.row_ecn_hold_clock at_ row hslot).of_frame rfl id rfl hclk_le
        · exact (hRel.clock_inv.row_ecn_hold_clock j rj hsj).clock_mono hclk_le }
  have hQ' : HostQueueInv mem laws s' (l ++ es) :=
    { owed_match := by
        rw [howed_eq]
        obtain ⟨ost, h1, h2, h3, h4, h5, h6⟩ := hRel.host_queue.owed_match
        refine ⟨ost, h1, by rw [hf_ol]; exact h2,
          fun k hk => by rw [hf_o, hf_os]; exact h3 k (by rwa [← hf_ol]), h4, ?_, ?_⟩
        · intro n entry hmem
          obtain ⟨j, rj, ends0, sq, tos, hop, tsp, tsv, tse, hsj, hid, hrst, hm⟩ := h5 n entry hmem
          by_cases hja : j = at_
          · subst j; obtain ⟨_, _, _, hr1⟩ := hslot; obtain ⟨_, _, _, hr2⟩ := hsj
            rw [hr1] at hr2; obtain rfl := Option.some.inj (ok_inj hr2)
            exact ⟨at_, row', ends0, sq, tos, hop, tsp, tsv, tse, (hslot_cases at_ row').mpr (Or.inl ⟨rfl, rfl⟩), hid, hrst, hm⟩
          · exact ⟨j, rj, ends0, sq, tos, hop, tsp, tsv, tse, (hslot_cases j rj).mpr (Or.inr ⟨hja, hsj⟩), hid, hrst, hm⟩
        · intro j rj ends0 sq tos hop tsp tsv tse hsj hrst
          rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
          · exact h6 at_ row ends0 sq tos hop tsp tsv tse hslot hrst
          · exact h6 j rj ends0 sq tos hop tsp tsv tse hsj hrst
      deferred_rows_sync := fun ⟨j, rj, hsj, hst, hcd⟩ => by
        rw [hf_dm]
        rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
        · exact hRel.host_queue.deferred_rows_sync ⟨at_, row, hslot, hst, hcd⟩
        · exact hRel.host_queue.deferred_rows_sync ⟨j, rj, hsj, hst, hcd⟩
      deferred_row_logged := fun j rj hsj hne hcd => by
        rw [hf_da]
        rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
        · exact List.mem_append_left _ (hRel.host_queue.deferred_row_logged at_ row hslot hne hcd)
        · exact List.mem_append_left _ (hRel.host_queue.deferred_row_logged j rj hsj hne hcd)
      deferred_owed_imp := fun hne => by rw [hf_ol]; exact hRel.host_queue.deferred_owed_imp (by rwa [← hf_dm])
      deferred_mask_bits := by rw [hf_dm]; exact hRel.host_queue.deferred_mask_bits
      deferred_at_far := fun hz => by rw [hf_da]; exact hRel.host_queue.deferred_at_far (by rwa [← hf_dm])
      reports_owed_sound := fun hf j rj hsj => by
        have hf0 := hrep_owed_imp hf
        rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
        · exact hRel.host_queue.reports_owed_sound hf0 at_ row hslot
        · exact hRel.host_queue.reports_owed_sound hf0 j rj hsj
      advice_owed_sound := fun hf j rj hsj => by
        rw [hf_ao] at hf
        rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
        · exact hRel.host_queue.advice_owed_sound hf at_ row hslot
        · exact hRel.host_queue.advice_owed_sound hf j rj hsj
      pending_reports_match := by
        rw [hrep_eq]
        obtain ⟨prs, h1, hnd_p, h2, h3⟩ := hRel.host_queue.pending_reports_match
        refine ⟨prs, h1, hnd_p, ?_, ?_⟩
        · intro j rj hsj
          rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
          · exact h2 at_ row hslot
          · exact h2 j rj hsj
        · intro n rep; rw [h3 n rep]; constructor
          · rintro ⟨j, rj, hsj, hid, hrp⟩
            by_cases hja : j = at_
            · subst j; obtain ⟨_, _, _, hr1⟩ := hslot; obtain ⟨_, _, _, hr2⟩ := hsj
              rw [hr1] at hr2; obtain rfl := Option.some.inj (ok_inj hr2)
              exact ⟨at_, row', (hslot_cases at_ row').mpr (Or.inl ⟨rfl, rfl⟩), hid, hrp⟩
            · exact ⟨j, rj, (hslot_cases j rj).mpr (Or.inr ⟨hja, hsj⟩), hid, hrp⟩
          · rintro ⟨j, rj, hsj, hid, hrp⟩
            rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
            · exact ⟨at_, row, hslot, hid, hrp⟩
            · exact ⟨j, rj, hsj, hid, hrp⟩ }
  have hact_cases : ∀ j rj c0, ActiveRowInc mem laws s' cs' (l ++ es) j rj c0 →
      (at_ = j ∧ row' = rj ∧ inc' = c0) ∨ (j ≠ at_ ∧ ActiveRowInc mem laws s cs l j rj c0) := by
    rintro j rj c0 ⟨hsj, hne, hlast, hm0⟩
    rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨hja, hsj⟩
    · simp only [cs', show slotRecordId at_ row' = nm from rfl, ↓reduceIte] at hlast
      rw [List.getLast?_append_of_ne_nil _ (by simp), List.getLast?_singleton, Option.some.injEq] at hlast
      exact Or.inl ⟨rfl, rfl, hlast⟩
    · have hne_id := hslot_ne_nm j rj hja hsj
      simp only [cs', hne_id, ↓reduceIte] at hlast
      exact Or.inr ⟨hja, hsj, hne, hlast, hrm_other_back _ _ _ hne_id hm0⟩
  have hlisten_clean' : ∀ n ∈ names (toHostLog (l ++ es)),
      Uniq.AllListenStartClean (cs' n) := by
    intro n hn c0 hc0 hnext
    have hn_old := (hnames_iff n).mp hn
    by_cases hnn : n = nm
    · subst n
      simp only [cs', ↓reduceIte, List.mem_append, List.mem_singleton] at hc0
      rcases hc0 with hi | rfl
      · exact hrows.listen_start_clean nm hn_old c0
          (by rw [hcs_nm]; exact List.mem_append_left _ hi) hnext
      · have nextEq : nextStart inc'.toConn = nextStart inc.toConn := by
          unfold nextStart
          rw [hinc'_proto]
        have prefixEq := Uniq.startPrefix_proj_protoRel
          (a₁ := inc'.agreed) (a₂ := inc.agreed) (l₁ := inc'.log) (l₂ := inc.log)
          (Or.inl hinc'_proto)
        rw [prefixEq]
        rw [nextEq] at hnext
        exact hrows.listen_start_clean nm hn_old inc hinc_mem hnext
    · simp only [cs', hnn, ↓reduceIte] at hc0
      exact hrows.listen_start_clean n hn_old c0 hc0 hnext
  have hRows' : RowsInv mem laws config key s' cs' (l ++ es) :=
    { count_ok := by obtain ⟨n, h1, h2⟩ := hrows.count_ok; exact ⟨n, hcnt_eq.trans h1, h2⟩
      gen_mono := fun j rj g hsj hmem => by
        rw [hnames_iff] at hmem
        rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
        · exact hrows.gen_mono at_ row g hslot hmem
        · exact hrows.gen_mono j rj g hsj hmem
      cold_mask_sound := fun j rj hsj => by
        rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
        · exact hrows.cold_mask_sound at_ row hslot
        · exact hrows.cold_mask_sound j rj hsj
      live_no_reset := fun j rj hsj hne => by
        rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
        · exact hrows.live_no_reset at_ row hslot hne
        · exact hrows.live_no_reset j rj hsj hne
      live_no_close_report := fun j rj hsj hne => by
        rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
        · exact hrows.live_no_close_report at_ row hslot hne
        · exact hrows.live_no_close_report j rj hsj hne
      est_fin_none := fun j rj hsj => by
        rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
        · exact hrows.est_fin_none at_ row hslot
        · exact hrows.est_fin_none j rj hsj
      est_recv_fin := fun j rj hsj => by
        rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
        · exact hrows.est_recv_fin at_ row hslot
        · exact hrows.est_recv_fin j rj hsj
      rx_shift_eq := fun j rj hsj => by
        rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
        · exact hrows.rx_shift_eq at_ row hslot
        · exact hrows.rx_shift_eq j rj hsj
      retrans_limits_wf := fun j rj hsj => by
        rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
        · exact hrows.retrans_limits_wf at_ row hslot
        · exact hrows.retrans_limits_wf j rj hsj
      syn_una_iss_sync := fun j rj hsj hft0 => by
        rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
        · exact hrows.syn_una_iss_sync at_ row hslot hft0
        · exact hrows.syn_una_iss_sync j rj hsj hft0
      ts_offset_sync := fun j rj hsj hft0 => by
        rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
        · exact hrows.ts_offset_sync at_ row hslot hft0
        · exact hrows.ts_offset_sync j rj hsj hft0
      receive_shift_sync := fun j rj hsj hft0 => by
        rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
        · exact hrows.receive_shift_sync at_ row hslot hft0
        · exact hrows.receive_shift_sync j rj hsj hft0
      pre_sync_clean := fun j rj hsj => by
        rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
        · exact hrows.pre_sync_clean at_ row hslot
        · exact hrows.pre_sync_clean j rj hsj
      send_max_le_buf := fun j rj hsj hft0 => by
        rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
        · exact hrows.send_max_le_buf at_ row hslot hft0
        · exact hrows.send_max_le_buf j rj hsj hft0
      reopen_no_syn_data := fun n hn c0 hc0 y m hcar => by
        rw [hnames_iff] at hn
        by_cases hnn : n = nm
        · subst n; simp only [cs', ↓reduceIte, List.mem_append, List.mem_singleton] at hc0
          rcases hc0 with hi | rfl
          · exact hrows.reopen_no_syn_data nm hn c0 (by rw [hcs_nm]; exact List.mem_append_left _ hi) y m hcar
          · exact hrows.reopen_no_syn_data nm hn inc hinc_mem y m hcar
        · simp only [cs', hnn, ↓reduceIte] at hc0
          exact hrows.reopen_no_syn_data n hn c0 hc0 y m hcar
      listen_start_clean := hlisten_clean'
      all_syns_ws := fun n hn c0 hc0 hnc => by
        rw [hnames_iff] at hn
        by_cases hnn : n = nm
        · subst n; simp only [cs', ↓reduceIte, List.mem_append, List.mem_singleton] at hc0
          rcases hc0 with hi | rfl
          · exact hrows.all_syns_ws nm hn c0 (by rw [hcs_nm]; exact List.mem_append_left _ hi) hnc
          · rw [hinc'_proto] at hnc ⊢; exact hrows.all_syns_ws nm hn inc hinc_mem hnc
        · simp only [cs', hnn, ↓reduceIte] at hc0
          exact hrows.all_syns_ws n hn c0 hc0 hnc
      slot_wf := fun j rj hsj => by
        rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨hja, hsj⟩
        · refine ⟨hwf_i.1, hwf_i.2.1, hwf_i.2.2.1, hwf_i.2.2.2.1, hwf_i.2.2.2.2.1, hwf_i.2.2.2.2.2.1,
            hwf_i.2.2.2.2.2.2.1, hwf_i.2.2.2.2.2.2.2.1, hwf_i.2.2.2.2.2.2.2.2.1, hwf_i.2.2.2.2.2.2.2.2.2.1,
            hwf_i.2.2.2.2.2.2.2.2.2.2.1, hwf_i.2.2.2.2.2.2.2.2.2.2.2.1, hwf_i.2.2.2.2.2.2.2.2.2.2.2.2.1,
            fun hcl => absurd hcl hne_cl,
            fun hl => by rw [hl] at hft; exact False.elim hft,
            fun _ => by
              obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17,
                f18, f19, f20, f21, f22, f23, f24, f25, f26, f27, f28, f29, _⟩ := hf_i
              exact ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17,
                f18, f19, f20, f21, f22, f23, f24, f25,
                ⟨Nat.le_trans hcm f26.1, f26.2.1, f26.2.2⟩,
                f27, f28, f29,
                inc', by simp [cs', show slotRecordId at_ row' = nm from rfl], hrm', hgen_pos⟩⟩
        · have hwf := hrows.slot_wf j rj hsj
          have hne_id := hslot_ne_nm j rj hja hsj
          refine ⟨hwf.1, hwf.2.1, hwf.2.2.1, hwf.2.2.2.1, hwf.2.2.2.2.1, hwf.2.2.2.2.2.1,
            hwf.2.2.2.2.2.2.1, hwf.2.2.2.2.2.2.2.1, hwf.2.2.2.2.2.2.2.2.1, hwf.2.2.2.2.2.2.2.2.2.1,
            hwf.2.2.2.2.2.2.2.2.2.2.1, hwf.2.2.2.2.2.2.2.2.2.2.2.1, hwf.2.2.2.2.2.2.2.2.2.2.2.2.1,
            hwf.2.2.2.2.2.2.2.2.2.2.2.2.2.1, ?_, ?_⟩
          · intro hl; obtain ⟨hw, c0, hgl, hm, hgp⟩ := hwf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hl
            exact ⟨hw, c0, by simp [cs', hne_id, hgl], hrm_other _ _ _ hne_id hm, hgp⟩
          · intro hft0
            obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17,
              f18, f19, f20, f21, f22, f23, f24, f25, f26, f27, f28, f29, c0, hgl, hm, hgp⟩ :=
              hwf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hft0
            exact ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17,
              f18, f19, f20, f21, f22, f23, f24, f25, f26, f27, f28, f29,
              c0, by simp [cs', hne_id, hgl], hrm_other _ _ _ hne_id hm, hgp⟩
      closed_inc_ended := fun n hn c0 hc0 hnot_own => by
        rw [hnames_iff] at hn
        have hc0_old : c0 ∈ cs n := by
          by_cases hnn : n = nm
          · subst n; simp only [cs', ↓reduceIte, List.mem_append, List.mem_singleton] at hc0
            rcases hc0 with hi | rfl
            · rw [hcs_nm]; exact List.mem_append_left _ hi
            · exact False.elim (hnot_own ⟨at_, row', (hslot_cases at_ row').mpr (Or.inl ⟨rfl, rfl⟩), hne_cl, rfl, hrm'⟩)
          · simp only [cs', hnn, ↓reduceIte] at hc0; exact hc0
        have hnot_own_old : ¬ ActiveRowOwns mem laws s l n c0 := by
          rintro ⟨j, rj, hsj, hne_j, hid, hm_j⟩
          by_cases hja : j = at_
          · subst j; obtain ⟨_, _, _, hr1⟩ := hslot; obtain ⟨_, _, _, hr2⟩ := hsj
            rw [hr1] at hr2; obtain rfl := Option.some.inj (ok_inj hr2)
            subst hid
            simp only [cs', show slotRecordId at_ row = nm from rfl, ↓reduceIte, List.mem_append, List.mem_singleton] at hc0
            rcases hc0 with hi | rfl
            · have hlink := hrec_nm.2.1; rw [hcs_nm, List.map_append, List.map_singleton] at hlink
              have hend_init : ∀ (bef : Option (Conn Msg)) (xs0 : List (Conn Msg)) (z : Conn Msg),
                  Linked bef (xs0 ++ [z]) → ∀ a ∈ xs0, ended a.proto = true := by
                intro bef xs0 z hl
                induction xs0 generalizing bef with
                | nil => intro _ ha; cases ha
                | cons u us ih =>
                  cases us with
                  | nil => simp only [List.cons_append, List.nil_append, Linked] at hl; intro a ha; rw [List.mem_singleton] at ha; subst ha; exact hl.1.1
                  | cons v vs => simp only [List.cons_append, Linked] at hl; intro a ha; rcases List.mem_cons.mp ha with rfl | hr; exact hl.1.1; exact ih (some u) hl.2 a hr
              have he := hend_init none (init.map Inc.toConn) inc.toConn hlink c0.toConn (List.mem_map.mpr ⟨c0, hi, rfl⟩)
              exact absurd he (by simp [Inc.toConn, hm_j.not_ended])
            · exact hnot_own ⟨at_, row', (hslot_cases at_ row').mpr (Or.inl ⟨rfl, rfl⟩), hne_cl, rfl, hrm'⟩
          · exact hnot_own ⟨j, rj, (hslot_cases j rj).mpr (Or.inr ⟨hja, hsj⟩), hne_j, hid,
              hrm_other _ _ _ (hid ▸ hslot_ne_nm j rj hja hsj) hm_j⟩
        obtain ⟨hend, hrest, hack⟩ := hrows.closed_inc_ended n hn c0 hc0_old hnot_own_old
        refine ⟨hend, hrest, fun hrec' => ?_⟩
        rw [hlat_eq] at hrec'
        have hht' : ∀ e0 ∈ toHostLog (l ++ es), ∀ ta, e0.time = some ta → ta ≤ t := fun e0 he0 ta hta => by
          have := hClk'.host_time_le e0 he0 ta hta; rwa [hf_clk, ← ht_eq_eff] at this
        have hack' := Uniq.ackDeadlinesOkCalls_of_recoverable hreads' hht' hrec' ((hnames_iff n).mpr hn)
          (fun c1 hc1 y m hcar => by
            by_cases hnn : n = nm
            · subst n; simp only [cs', ↓reduceIte, List.mem_append, List.mem_singleton] at hc1
              rcases hc1 with hi | rfl
              · exact hrows.reopen_no_syn_data nm hn c1 (by rw [hcs_nm]; exact List.mem_append_left _ hi) y m hcar
              · exact hrows.reopen_no_syn_data nm hn inc hinc_mem y m hcar
            · simp only [cs', hnn, ↓reduceIte] at hc1; exact hrows.reopen_no_syn_data n hn c1 hc1 y m hcar)
          (hlisten_clean' n ((hnames_iff n).mpr hn)) hc0
          (fun hnc => by
            by_cases hnn : n = nm
            · subst n; simp only [cs', ↓reduceIte, List.mem_append, List.mem_singleton] at hc0
              rcases hc0 with hi | rfl
              · exact hrows.all_syns_ws nm hn c0 (by rw [hcs_nm]; exact List.mem_append_left _ hi) hnc
              · rw [hinc'_proto] at hnc ⊢; exact hrows.all_syns_ws nm hn inc hinc_mem hnc
            · simp only [cs', hnn, ↓reduceIte] at hc0; exact hrows.all_syns_ws n hn c0 hc0 hnc)
        obtain ⟨net0, _, htr0, _⟩ := hrest
        exact ⟨hack', finishedAckOkCalls_of_ended_of_ackDeadlinesOkCalls htr0.2.2.2.2.1 hend hack'⟩
      unique_tcb := fun i1 i2 r1 r2 hne hs1 hs2 hft1 hft2 => by
        rcases (hslot_cases i1 r1).mp hs1 with ⟨rfl, rfl⟩ | ⟨_, hs1⟩
        · rcases (hslot_cases i2 r2).mp hs2 with ⟨rfl, rfl⟩ | ⟨_, hs2⟩
          · exact absurd rfl hne
          · exact hrows.unique_tcb at_ i2 row r2 hne hslot hs2 hft1 hft2
        · rcases (hslot_cases i2 r2).mp hs2 with ⟨rfl, rfl⟩ | ⟨_, hs2⟩
          · exact hrows.unique_tcb i1 at_ r1 row hne hs1 hslot hft1 hft2
          · exact hrows.unique_tcb i1 i2 r1 r2 hne hs1 hs2 hft1 hft2
      unique_listen := fun i1 i2 r1 r2 hne hs1 hs2 hl1 hl2 hp => by
        rcases (hslot_cases i1 r1).mp hs1 with ⟨rfl, rfl⟩ | ⟨_, hs1⟩
        · rw [hl1] at hft; exact False.elim hft
        · rcases (hslot_cases i2 r2).mp hs2 with ⟨rfl, rfl⟩ | ⟨_, hs2⟩
          · rw [hl2] at hft; exact False.elim hft
          · exact hrows.unique_listen i1 i2 r1 r2 hne hs1 hs2 hl1 hl2 hp
      reopen_saved_sync := fun j rj c0 ha hftw => by
        rcases hact_cases j rj c0 ha with ⟨rfl, rfl, rfl⟩ | ⟨hja, ha0⟩
        · obtain ⟨state, reopened, sv, pre, prev, saved, hcs_eq, body, bodySeat⟩ :=
            hrows.reopen_saved_sync at_ row inc ⟨hslot, hne_cl, hinc_last, hrm⟩ hftw
          have hinit_eq : init = pre ++ [prev] := by
            have h1 : init ++ [inc] = (pre ++ [prev]) ++ [inc] := by
              rw [← hcs_nm, hcs_eq]; simp [List.append_assoc]
            exact List.append_cancel_right h1
          refine ⟨state, reopened, sv, pre, prev, saved, ?_, ?_, by reopen_seat bodySeat⟩
          · simp [cs', show slotRecordId at_ row' = nm from rfl, hinit_eq, List.append_assoc]
          · change TcpLayerTopTimersTickSlot.ReopenBody config key inc' prev sv row.settings
              row.reopen.prev_max row.ends ((bufLaw laws).view row.recv_buffer.storage).length
              row.now.val
            unfold TcpLayerTopTimersTickSlot.ReopenBody at body ⊢
            rw [show inc'.pair = inc.pair from rfl, hinc'_ent]
            have foldSame : ∀ initial : Settings,
                Settings.read initial (entries inc.log ++ [.icmp t ie, .congestion t cv]) =
                  Settings.read initial (entries inc.log) := by
              intro initial
              rw [Settings.read_append]
              rfl
            have observers :
                nagleOn tcpEndpointConfig (entries inc.log ++ [.icmp t ie, .congestion t cv]) =
                    nagleOn tcpEndpointConfig (entries inc.log) ∧
                cubicOn (entries inc.log ++ [.icmp t ie, .congestion t cv]) =
                    cubicOn (entries inc.log) ∧
                r2Now tcpEndpointConfig (entries inc.log ++ [.icmp t ie, .congestion t cv]) =
                    r2Now tcpEndpointConfig (entries inc.log) ∧
                userTimeoutNow (entries inc.log ++ [.icmp t ie, .congestion t cv]) =
                    userTimeoutNow (entries inc.log) ∧
                keepAliveNow tcpEndpointConfig (entries inc.log ++ [.icmp t ie, .congestion t cv]) =
                    keepAliveNow tcpEndpointConfig (entries inc.log) ∧
                reportsOn tcpEndpointConfig (entries inc.log ++ [.icmp t ie, .congestion t cv]) =
                    reportsOn tcpEndpointConfig (entries inc.log) ∧
                diffservNow tcpEndpointConfig (entries inc.log ++ [.icmp t ie, .congestion t cv]) =
                    diffservNow tcpEndpointConfig (entries inc.log) ∧
                ttlNow tcpEndpointConfig (entries inc.log ++ [.icmp t ie, .congestion t cv]) =
                    ttlNow tcpEndpointConfig (entries inc.log) := by
              simp only [nagleOn, cubicOn, r2Now, userTimeoutNow, keepAliveNow, reportsOn,
                diffservNow, ttlNow, settingsNow, foldSame, lastCall_append2_icmp_cong, and_self]
            obtain ⟨nagle, cubic, r2, ut, ka, reports, diffserv, ttl⟩ := observers
            rw [nagle, cubic, r2, ut, ka, reports, diffserv, ttl]
            exact body
        · obtain ⟨state, reopened, sv, pre, prev, saved, hcs_eq, body, bodySeat⟩ :=
            hrows.reopen_saved_sync j rj c0 ha0 hftw
          exact ⟨state, reopened, sv, pre, prev, saved,
            by simp [cs', hslot_ne_nm j rj hja ha0.1, hcs_eq], body, bodySeat⟩ }
  have hNb' : NotBeforeInv mem laws s' cs' (l ++ es) :=
    { rto_floor := fun j rj c0 ha hne => by
        rcases hact_cases j rj c0 ha with ⟨rfl, rfl, rfl⟩ | ⟨-, ha0⟩
        · exact hnb.rto_floor at_ row inc ⟨hslot, hne_cl, hinc_last, hrm⟩ hne
        · exact hnb.rto_floor j rj c0 ha0 hne
      persist_floor := fun j rj c0 ha hne => by
        rcases hact_cases j rj c0 ha with ⟨rfl, rfl, rfl⟩ | ⟨-, ha0⟩
        · exact hnb.persist_floor at_ row inc ⟨hslot, hne_cl, hinc_last, hrm⟩ hne
        · exact hnb.persist_floor j rj c0 ha0 hne
      persist_at_una := fun j rj c0 ha => by
        rcases hact_cases j rj c0 ha with ⟨rfl, rfl, rfl⟩ | ⟨-, ha0⟩
        · exact (hnb.persist_at_una at_ row inc ⟨hslot, hne_cl, hinc_last, hrm⟩).clock_mono
            (by rw [hf_clk]; exact hclk_le)
        · exact (hnb.persist_at_una j rj c0 ha0).clock_mono (by rw [hf_clk]; exact hclk_le)
      time_wait_exact := fun j rj c0 ha htw => by
        rcases hact_cases j rj c0 ha with ⟨rfl, rfl, rfl⟩ | ⟨-, ha0⟩
        · rw [hinc'_proto]; exact hnb.time_wait_exact at_ row inc ⟨hslot, hne_cl, hinc_last, hrm⟩ htw
        · exact hnb.time_wait_exact j rj c0 ha0 htw
      time_wait_only := fun j rj hsj hntw => by
        rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
        · exact hnb.time_wait_only at_ row hslot hntw
        · exact hnb.time_wait_only j rj hsj hntw
      user_timeout_valid := fun j rj hsj hne => by
        rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
        · exact hnb.user_timeout_valid at_ row hslot hne
        · exact hnb.user_timeout_valid j rj hsj hne
      idle_positive_and_eligible := fun j rj hsj hne => by
        rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
        · exact hnb.idle_positive_and_eligible at_ row hslot hne
        · exact hnb.idle_positive_and_eligible j rj hsj hne
      idle_deadlines_exact := fun j rj hsj => by
        rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
        · exact hnb.idle_deadlines_exact at_ row hslot
        · exact hnb.idle_deadlines_exact j rj hsj
      rtt_min_floor := fun j rj hsj => by
        rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
        · exact hnb.rtt_min_floor at_ row hslot
        · exact hnb.rtt_min_floor j rj hsj
      timers_wake_eq := fun j rj hsj => by
        rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
        · exact hnb.timers_wake_eq at_ row hslot
        · exact hnb.timers_wake_eq j rj hsj }
  have hDue' : DueInv mem laws s' cs' (l ++ es) :=
    { owed_conn_replies := fun j rj c0 ha hne => by
        rcases hact_cases j rj c0 ha with ⟨rfl, rfl, rfl⟩ | ⟨-, ha0⟩
        · rw [hinc'_proto] at hne
          rcases hdue.owed_conn_replies at_ row inc ⟨hslot, hne_cl, hinc_last, hrm⟩ hne with h1 | h2
          · exact Or.inl (how h1)
          · exact Or.inr h2
        · exact hdue.owed_conn_replies j rj c0 ha0 hne
      active_open_syn_due := fun j rj c0 ha hss hnx => by
        rcases hact_cases j rj c0 ha with ⟨rfl, rfl, rfl⟩ | ⟨-, ha0⟩
        · exact absurd hss hnot_ss
        · rw [hf_clk]
          exact (hdue.active_open_syn_due j rj c0 ha0 hss hnx).imp id
            (fun h => ⟨h.1, h.2.imp id (fun hfar => hfar.trans (Nat.add_le_add_right hclk_le _))⟩)
      ack_deadline_armed := fun j rj c0 idx rx ha hidx hna hno => by
        rcases hact_cases j rj c0 ha with ⟨rfl, rfl, rfl⟩ | ⟨-, ha0⟩
        · rw [hinc'_proto] at hidx hna hno
          obtain ⟨a1, a2, a3, hdisj⟩ := hdue.ack_deadline_armed at_ row inc idx rx ⟨hslot, hne_cl, hinc_last, hrm⟩ hidx hna hno
          refine ⟨a1, a2, a3, ?_⟩
          rcases hdisj with ⟨ha1, ho1⟩ | ⟨d2a, d2b, hdef⟩ | d3
          · exact Or.inl ⟨ha1, how ho1⟩
          · exact Or.inr (Or.inl ⟨d2a, d2b, hdef.imp ackDeferredBelow_append_right (fun hle => by rw [hf_clk]; omega)⟩)
          · exact Or.inr (Or.inr d3)
        · obtain ⟨a1, a2, a3, hdisj⟩ := hdue.ack_deadline_armed j rj c0 idx rx ha0 hidx hna hno
          refine ⟨a1, a2, a3, ?_⟩
          rcases hdisj with d1 | ⟨d2a, d2b, hdef⟩ | d3
          · exact Or.inl d1
          · exact Or.inr (Or.inl ⟨d2a, d2b, hdef.imp ackDeferredBelow_append_right (fun hle => by rw [hf_clk]; omega)⟩)
          · exact Or.inr (Or.inr d3)
      unacked_rto_armed := fun j rj c0 t0 ha heo => by
        rw [hf_clk]
        rcases hact_cases j rj c0 ha with ⟨rfl, rfl, rfl⟩ | ⟨-, ha0⟩
        · rw [hinc'_proto] at heo
          obtain ⟨hlt, hdisj⟩ := hdue.unacked_rto_armed at_ row inc t0 ⟨hslot, hne_cl, hinc_last, hrm⟩ heo
          dsimp only [row']
          exact ⟨hlt, hdisj.imp (fun h1 => h1.imp how id) (fun h2 => h2.imp id (fun hfar => hfar.clock_mono hclk_le))⟩
        · obtain ⟨hlt, hdisj⟩ := hdue.unacked_rto_armed j rj c0 t0 ha0 heo
          exact ⟨hlt, hdisj.imp id (fun h2 => h2.imp id (fun hfar => hfar.clock_mono hclk_le))⟩
      unacked_retransmit_armed := fun j rj c0 ha hlt => by
        rw [hf_clk]
        rcases hact_cases j rj c0 ha with ⟨rfl, rfl, rfl⟩ | ⟨-, ha0⟩
        · have h0 := hdue.unacked_retransmit_armed at_ row inc ⟨hslot, hne_cl, hinc_last, hrm⟩ hlt
          dsimp only [row']
          exact h0.imp id (fun h => h.imp (fun hfar => hfar.clock_mono hclk_le)
            (fun hq => hq.imp (fun c => ⟨c.1, c.2.imp how id⟩) id))
        · exact (hdue.unacked_retransmit_armed j rj c0 ha0 hlt).imp id
            (fun h => h.imp (fun hfar => hfar.clock_mono hclk_le) id)
      zwp_armed := fun j rj c0 b ha hpw hlen => by
        rw [hf_clk]
        rcases hact_cases j rj c0 ha with ⟨rfl, rfl, rfl⟩ | ⟨-, ha0⟩
        · rw [hinc'_proto] at hpw
          obtain ⟨h1, h2⟩ := hdue.zwp_armed at_ row inc b ⟨hslot, hne_cl, hinc_last, hrm⟩ hpw hlen
          dsimp only [row']
          exact ⟨fun heq => (h1 heq).imp (fun h => h.imp how id) (fun h => h.imp id (fun hz3 => hz3.imp id (fun hfar => hfar.clock_mono hclk_le))),
                 fun hlt => (h2 hlt).imp (fun h => h.imp how id) (fun h => h.imp id (fun hfar => hfar.clock_mono hclk_le))⟩
        · obtain ⟨h1, h2⟩ := hdue.zwp_armed j rj c0 b ha0 hpw hlen
          exact ⟨fun heq => (h1 heq).imp id (fun h => h.imp id (fun hz3 => hz3.imp id (fun hfar => hfar.clock_mono hclk_le))),
                 fun hlt => (h2 hlt).imp id (fun h => h.imp id (fun hfar => hfar.clock_mono hclk_le))⟩
      fin_queued_progress := fun j rj c0 ha hq => by
        rw [hf_clk]
        rcases hact_cases j rj c0 ha with ⟨rfl, rfl, rfl⟩ | ⟨-, ha0⟩
        · rcases hdue.fin_queued_progress at_ row inc ⟨hslot, hne_cl, hinc_last, hrm⟩ hq with (ho | hcd) | d2 | d3 | d4
          · exact Or.inl (Or.inl (how ho))
          · exact Or.inl (Or.inr hcd)
          · exact Or.inr (Or.inl d2)
          · exact Or.inr (Or.inr (Or.inl d3))
          · exact Or.inr (Or.inr (Or.inr (d4.trans (Nat.add_le_add_right hclk_le _))))
        · rcases hdue.fin_queued_progress j rj c0 ha0 hq with d1 | d2 | d3 | d4
          · exact Or.inl d1
          · exact Or.inr (Or.inl d2)
          · exact Or.inr (Or.inr (Or.inl d3))
          · exact Or.inr (Or.inr (Or.inr (by omega)))
      fin_queued_ready := fun j rj c0 ha hq huna hbuf hfree => by
        rcases hact_cases j rj c0 ha with ⟨rfl, rfl, rfl⟩ | ⟨-, ha0⟩
        · rcases hdue.fin_queued_ready at_ row inc ⟨hslot, hne_cl, hinc_last, hrm⟩ hq huna hbuf hfree with ho | hc
          · exact Or.inl (how ho)
          · exact Or.inr hc
        · exact hdue.fin_queued_ready j rj c0 ha0 hq huna hbuf hfree
      unsent_progress := fun j rj c0 ha hft0 hns hlen huna => by
        rw [hf_clk]
        rcases hact_cases j rj c0 ha with ⟨rfl, rfl, rfl⟩ | ⟨-, ha0⟩
        · rcases hdue.unsent_progress at_ row inc ⟨hslot, hne_cl, hinc_last, hrm⟩ hft0 hns hlen huna with (ho | hcd) | d2 | d3
          · exact Or.inl (Or.inl (how ho))
          · exact Or.inl (Or.inr hcd)
          · exact Or.inr (Or.inl d2)
          · exact Or.inr (Or.inr (d3.trans (Nat.add_le_add_right hclk_le _)))
        · rcases hdue.unsent_progress j rj c0 ha0 hft0 hns hlen huna with d1 | d2 | d3
          · exact Or.inl d1
          · exact Or.inr (Or.inl d2)
          · exact Or.inr (Or.inr (by omega))
      pending_reset_tracked := fun j rj hsj hnr => by
        rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
        · exact how (hdue.pending_reset_tracked at_ row hslot hnr)
        · exact hdue.pending_reset_tracked j rj hsj hnr
      pending_report_pullable := fun j rj c0 ha hnp => by
        rcases hact_cases j rj c0 ha with ⟨rfl, rfl, rfl⟩ | ⟨-, ha0⟩
        · exact False.elim (hnp (by rw [hinc'_ent]; exact hno'))
        · obtain ⟨hp1, hp2⟩ := hdue.pending_report_pullable j rj c0 ha0 hnp
          exact ⟨hp1, hrep_owed_true hp2⟩ }
  have hRel' : TcpTopRel mem laws config key s' (l ++ es) (h ++ xs) :=
    { kept := hKept', clock_inv := hClk', host_queue := hQ',
      witness := ⟨cs', hreads', hRows', hNb', hDue'⟩
      no_wire_close := by
        rw [hthl]
        exact hRel.no_wire_close.append
          ((NoWireClose.conn (by intro _ equal; cases equal)).append
            (NoWireClose.conn (by intro _ equal; cases equal)))
      open_first := by
        rw [hthl]
        exact hRel.open_first.append
          ((NoActiveOpen.conn (by intro _ _ _ _ equal; cases equal)).append
            (NoActiveOpen.conn (by intro _ _ _ _ equal; cases equal))) }
  have hAt : r.At t es := fun e0 he0 ta hta => by
    simp only [es, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at he0
    rcases he0 with rfl | rfl <;> (simp only [r, Rfc.time, tcpHostForm, HostCalls.form, ev1, ev2, x1, x2,
      CallsEv.time, HostEv.time, Ev.time, Entry.time, Option.some.injEq] at hta; exact hta.symm)
  have hOT : OnTime r l es t t := by
    intro hrec
    obtain ⟨hack_l, hfin_l, hlive_l⟩ :=
      ackDeadlines_and_live_of_rel_recoverable hRel.clock_inv hreads hrows (by rw [ht_eq_eff]; exact hclk_le) hrec
    refine recoverable_of_rel_at hClk' hQ' hreads' hRows' (by rw [hf_clk, ht_eq_eff])
      ?_ ?_ ?_ hKept'.allowed.2.2.2.2.1
    · intro n hn c0 hc0
      rw [hnames_iff] at hn
      by_cases hnn : n = nm
      · subst n; simp only [cs', ↓reduceIte, List.mem_append, List.mem_singleton] at hc0
        rcases hc0 with hi | rfl
        · exact ackDeadlinesOkCalls_append_right (hack_l nm hn c0 (by rw [hcs_nm]; exact List.mem_append_left _ hi))
        · rw [hinc'_proto]; exact ackDeadlinesOkCalls_append_right (hack_l nm hn inc hinc_mem)
      · simp only [cs', hnn, ↓reduceIte] at hc0
        exact ackDeadlinesOkCalls_append_right (hack_l n hn c0 hc0)
    · intro n hn c0 hc0 hna'
      have hend := (hRows'.closed_inc_ended n hn c0 hc0 hna').1
      rw [hnames_iff] at hn
      have hc0_old : c0 ∈ cs n := by
        by_cases hnn : n = nm
        · subst n; simp only [cs', ↓reduceIte, List.mem_append, List.mem_singleton] at hc0
          rcases hc0 with hi | rfl
          · rw [hcs_nm]; exact List.mem_append_left _ hi
          · rw [hinc'_proto, hrm.not_ended] at hend; cases hend
        · simp only [cs', hnn, ↓reduceIte] at hc0; exact hc0
      have hna_old : ¬ ActiveRowOwns mem laws s l n c0 := by
        rintro ⟨_, _, _, _, _, hm⟩; rw [hm.not_ended] at hend; cases hend
      exact finishedAckOkCalls_append_right (hfin_l n hn c0 hc0_old hna_old)
    · intro j rj c0 ha idx rx hidx hna
      rcases hact_cases j rj c0 ha with ⟨rfl, rfl, rfl⟩ | ⟨-, ha0⟩
      · rw [hinc'_proto] at hidx hna
        rcases hlive_l at_ row inc ⟨hslot, hne_cl, hinc_last, hrm⟩ idx rx hidx hna with
          ⟨k, tx, hik, hk, htm, hacks⟩ | hlt | hdb
        · exact Or.inl ⟨k, tx, hik, by rwa [hinc'_proto], htm.imp id ackDeferredBelow_append_right, by rwa [hinc'_proto]⟩
        · exact Or.inr (Or.inl hlt)
        · exact Or.inr (Or.inr (ackDeferredBelow_append_right hdb))
      · rcases hlive_l j rj c0 ha0 idx rx hidx hna with ⟨k, tx, hik, hk, htm, hacks⟩ | hlt | hdb
        · exact Or.inl ⟨k, tx, hik, hk, htm.imp id ackDeferredBelow_append_right, hacks⟩
        · exact Or.inr (Or.inl hlt)
        · exact Or.inr (Or.inr (ackDeferredBelow_append_right hdb))
  exact ⟨.Done, s', harr, trivial, Or.inl ⟨es, hRel', hAt, hOT, (fun h0 => by cases h0), (fun _ h0 => by cases h0)⟩⟩

#print axioms arrive_icmp_matched_quiet
#print axioms arrive_icmp_report_on
#print axioms arrive_icmp_path_mtu_cong

end TcpLayerTopHandshakeArriveIcmp
