import FictionetEngineDns
import DnsProtoSpec
import DnsResolver

/-! # DNS engine configuration, endpoints, ports and retry timing against `rfc/dns`

Every top theorem connects the Aeneas translation of `engines/dns/src/lib.rs`
directly to `DnsProtoSpec` and `DnsResolver` (RFC 791 3.1, RFC 1035 4.2.1/7.1/7.2,
RFC 5452 9.2, RFC 6891 6.2.3, RFC 8200 3).

* `endpoint_valid_rfc`: `Endpoint::valid` is `Dns.Endpoint.Valid`.
* `endpoint_same_addr_rfc`: `Endpoint::same_addr` is address equality in `Dns.Endpoint`,
  implying `Dns.Endpoint.SameFamily`.
* `usable_port_rfc`: `Config::usable_port` accepts `port` iff `Dns.QueryPortRange` holds
  and `port` is not in the configured excluded ports (`Dns.PortExclusionsUnavailable`).
* `udp_delay_rfc`: `Config::udp_delay` meets `Dns.Resolver.TimeoutOk` (RFC 1035 4.2.1, 7.2).
* `new_config_rfc`: `Dns::new` returns `some` only when `MinIntervalOk`, `NoHistoryRttOk`,
  UDP receive payload >= 512, positive work and retry limits, and `Dns.Endpoint.Valid`
  for every configured source and listener hold. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns

namespace DnsEngineConfig

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

local macro "epOf(" e:term ")" : term =>
  `(Dns.Endpoint.mk
    ((($e).addr.val.take (if ($e).wide then 16 else 4)).map (fun b : Std.U8 => UInt8.ofBitVec b.bv))
    (Fin.mk ($e).port.bv.toNat ($e).port.bv.isLt))

local macro "portOf(" p:term ")" : term =>
  `(Fin.mk ($p).bv.toNat ($p).bv.isLt)

/-! ## Helpers for `UScalar`, `table.any` and `Endpoint` -/

private theorem ok_of_spec {α : Type _} {m : Result α} {P : α → Prop} (h : m ⦃ P ⦄) :
    ∃ v, m = ok v ∧ P v := by
  cases m <;> simp_all

private theorem bind_eq_ok {α β : Type _} {m : Result α} {f : α → Result β} {y : β}
    (h : (m >>= f) = ok y) : ∃ x, m = ok x ∧ f x = ok y := by
  cases hm : m with
  | ret x => rw [hm] at h; simp only [bind_tc_ok] at h; exact ⟨x, rfl, h⟩
  | vis e k =>
    rw [hm, bind_tc_vis] at h
    have h1 : (ok y : Result β) ⦃ fun _ => True ⦄ := by simp
    rw [← h] at h1; simp at h1
  | div =>
    rw [hm, bind_tc_div] at h
    have h1 : (ok y : Result β) ⦃ fun _ => True ⦄ := by simp
    rw [← h] at h1; simp at h1

private theorem usize_add_ok (a b : Std.Usize) (h : a.val + b.val ≤ Usize.max) :
    ∃ z : Std.Usize, a + b = ok z ∧ z.val = a.val + b.val := by
  obtain ⟨z, hz, hzv⟩ := ok_of_spec (UScalar.add_spec (x := a) (y := b) (by scalar_tac))
  exact ⟨z, hz, by simpa using hzv⟩

private theorem u64_add_ok (a b : Std.U64) (h : a.val + b.val ≤ U64.max) :
    ∃ z : Std.U64, a + b = ok z ∧ z.val = a.val + b.val := by
  obtain ⟨z, hz, hzv⟩ := ok_of_spec (UScalar.add_spec (x := a) (y := b) (by scalar_tac))
  exact ⟨z, hz, by simpa using hzv⟩

private theorem u64_div_ok (a b : Std.U64) (hb : b.val ≠ 0) :
    ∃ z : Std.U64, a / b = ok z ∧ z.val = a.val / b.val :=
  UScalar.div_spec a (by scalar_tac)

private theorem u8_ofBitVec_inj {a b : Std.U8}
    (h : UInt8.ofBitVec a.bv = UInt8.ofBitVec b.bv) : a = b := by
  have hbv : a.bv = b.bv := congrArg UInt8.toBitVec h
  exact UScalar.eq_of_val_eq (congrArg BitVec.toNat hbv)

private theorem same_addr_loop_spec (a b : Array Std.U8 16#usize) (count : Std.Usize)
    (hc : count.val ≤ 16) :
    ∀ (k : Nat) (at_ : Std.Usize), at_.val + k = count.val →
      ∃ r, Endpoint.same_addr_loop a b count at_ = ok r ∧
        (r = true ↔ ∀ i (hi : i < 16), at_.val ≤ i → i < count.val →
          a.val[i]'(by rw [a.property]; exact hi) = b.val[i]'(by rw [b.property]; exact hi)) := by
  intro k
  induction k with
  | zero =>
    intro at_ hk
    have hge : ¬ (at_ < count) := by scalar_tac
    refine ⟨true, ?_, ?_⟩
    · unfold Endpoint.same_addr_loop; simp [hge]
    · constructor
      · intro _ i _ h1 h2; omega
      · intro _; rfl
  | succ k ih =>
    intro at_ hk
    have hlt : at_ < count := by scalar_tac
    have hlt16 : at_.val < 16 := by omega
    have ha : Array.index_usize a at_ = ok (a.val[at_.val]'(by rw [a.property]; exact hlt16)) := by
      simp [Array.index_usize, Slice.index_usize,
        List.getElem?_eq_getElem (by rw [a.property]; exact hlt16)]
    have hb : Array.index_usize b at_ = ok (b.val[at_.val]'(by rw [b.property]; exact hlt16)) := by
      simp [Array.index_usize, Slice.index_usize,
        List.getElem?_eq_getElem (by rw [b.property]; exact hlt16)]
    by_cases heq : a.val[at_.val]'(by rw [a.property]; exact hlt16) =
        b.val[at_.val]'(by rw [b.property]; exact hlt16)
    · obtain ⟨at1, hat1, hat1v⟩ := usize_add_ok at_ 1#usize (by scalar_tac)
      obtain ⟨r, hr, hiff⟩ := ih at1 (by simp at hat1v; omega)
      refine ⟨r, ?_, ?_⟩
      · unfold Endpoint.same_addr_loop
        simp [hlt, ha, hb, heq, hat1, hr]
      · constructor
        · intro hr1 i hi h1 h2
          by_cases hia : i = at_.val
          · subst hia; exact heq
          · exact hiff.mp hr1 i hi (by simp at hat1v; omega) h2
        · intro hall
          exact hiff.mpr (fun i hi h1 h2 => hall i hi (by simp at hat1v; omega) h2)
    · refine ⟨false, ?_, ?_⟩
      · have hneq : (a.val[at_.val]'(by rw [a.property]; exact hlt16)).val ≠
            (b.val[at_.val]'(by rw [b.property]; exact hlt16)).val :=
          fun h => heq (UScalar.eq_of_val_eq h)
        unfold Endpoint.same_addr_loop
        simp [hlt, ha, hb, hneq]
      · constructor
        · intro hf; cases hf
        · intro hall
          exact absurd (hall at_.val hlt16 (le_refl _) (by omega)) heq

private theorem table_any_loop_spec {T K : Type _} {N : Std.Usize}
    (inst : table.Test K T) (rows : Array T N) (count : Std.Usize) (test : K)
    (P : T → Prop) (hinst : ∀ x, ∃ b, inst.test test x = ok b ∧ (b = true ↔ P x))
    (hc : count.val ≤ N.val) :
    ∀ (k : Nat) (at_ : Std.Usize), at_.val + k = count.val →
      ∃ r, table.any_loop inst rows count test at_ = ok r ∧
        (r = true ↔ ∃ (i : Nat) (hi : i < N.val), at_.val ≤ i ∧ i < count.val ∧
          P (rows.val[i]'(by rw [rows.property]; exact hi))) := by
  intro k
  induction k with
  | zero =>
    intro at_ hk
    have hge : ¬ (at_ < count) := by scalar_tac
    refine ⟨false, ?_, ?_⟩
    · unfold table.any_loop; simp [hge]
    · constructor
      · intro hf; cases hf
      · rintro ⟨i, _, h1, h2, -⟩; omega
  | succ k ih =>
    intro at_ hk
    have hlt : at_ < count := by scalar_tac
    have hltN : at_ < N := by scalar_tac
    have hltNv : at_.val < rows.val.length := by rw [rows.property]; scalar_tac
    have hrow : Array.index_usize rows at_ = ok (rows.val[at_.val]'hltNv) := by
      simp [Array.index_usize, Slice.index_usize, List.getElem?_eq_getElem hltNv]
    obtain ⟨b, hb, hbiff⟩ := hinst (rows.val[at_.val]'hltNv)
    cases b with
    | true =>
      refine ⟨true, ?_, ?_⟩
      · unfold table.any_loop; simp [hlt, hltN, hrow, hb]
      · constructor
        · intro _; exact ⟨at_.val, by scalar_tac, le_refl _, by omega, hbiff.mp rfl⟩
        · intro _; rfl
    | false =>
      obtain ⟨at1, hat1, hat1v⟩ := usize_add_ok at_ 1#usize (by scalar_tac)
      obtain ⟨r, hr, hiff⟩ := ih at1 (by simp at hat1v; omega)
      refine ⟨r, ?_, ?_⟩
      · unfold table.any_loop; simp [hlt, hltN, hrow, hb, hat1, hr]
      · constructor
        · intro hr1
          obtain ⟨i, hi, h1, h2, hp⟩ := hiff.mp hr1
          exact ⟨i, hi, by simp at hat1v; omega, h2, hp⟩
        · rintro ⟨i, hi, h1, h2, hp⟩
          by_cases hia : i = at_.val
          · subst hia; exact absurd (hbiff.mpr hp) (by decide)
          · exact hiff.mpr ⟨i, hi, by simp at hat1v; omega, h2, hp⟩

/-! ## Top theorems against `rfc/dns` -/

/-- RFC 791 3.1, RFC 8200 3, RFC 1035 4.2.1/4.2.2: `Endpoint::valid` holds iff
the translated endpoint meets `Dns.Endpoint.Valid` (4 or 16 address octets and
a nonzero port). -/
theorem endpoint_valid_rfc (e : Endpoint) :
    ∃ r, Endpoint.valid e = ok r ∧ (r = true ↔ Dns.Endpoint.Valid epOf(e)) := by
  refine ⟨decide (e.port > 0#u16), ?_, ?_⟩
  · unfold Endpoint.valid; simp
  · constructor
    · intro h
      have hp : 0 < e.port.val := by
        have : e.port > 0#u16 := of_decide_eq_true h
        scalar_tac
      refine ⟨?_, hp⟩
      cases e.wide with
      | false =>
        left
        simp [List.length_map, List.length_take, e.addr.property]
      | true =>
        right
        simp [List.length_map, List.length_take, e.addr.property]
    · intro h
      have hp : 0 < e.port.val := h.2
      apply decide_eq_true
      scalar_tac

/-- RFC 791 3.1, RFC 8200 3: `Endpoint::same_addr` checks exact address
equality (same family and same octets) in `Dns.Endpoint`, implying
`Dns.Endpoint.SameFamily`. -/
theorem endpoint_same_addr_rfc (a b : Endpoint) :
    ∃ r, Endpoint.same_addr a b = ok r ∧
      (r = true ↔ epOf(a).addr = epOf(b).addr) ∧
      (r = true → Dns.Endpoint.SameFamily epOf(a) epOf(b)) := by
  by_cases hw : a.wide = b.wide
  · have hcount : Endpoint.octets a = ok (if a.wide then 16#usize else 4#usize) := by
      unfold Endpoint.octets; cases a.wide <;> rfl
    have hc : (if a.wide then 16#usize else 4#usize).val ≤ 16 := by
      cases a.wide <;> decide
    obtain ⟨r, hr, hiff⟩ := same_addr_loop_spec a.addr b.addr
      (if a.wide then 16#usize else 4#usize) hc
      (if a.wide then 16 else 4) 0#usize (by cases a.wide <;> rfl)
    refine ⟨r, ?_, ?_, ?_⟩
    · unfold Endpoint.same_addr
      rw [hw] at hcount hr
      simp [hw, hcount, hr]
    · rw [hiff, hw]
      have hlen : (if b.wide then 16#usize else 4#usize).val = (if b.wide then 16 else 4) := by
        cases b.wide <;> rfl
      rw [hlen]
      have ha16 : a.addr.val.length = 16 := a.addr.property
      have hb16 : b.addr.val.length = 16 := b.addr.property
      have hle : (if b.wide then 16 else 4) ≤ 16 := by cases b.wide <;> decide
      constructor
      · intro hall
        apply List.ext_getElem
        · simp [List.length_map, List.length_take, ha16, hb16]
        · intro i h1 h2
          simp only [List.length_map, List.length_take, ha16] at h1
          have hi : i < (if b.wide then 16 else 4) := by omega
          have hi16 : i < 16 := by omega
          simp only [List.getElem_map, List.getElem_take]
          exact congrArg (fun x : Std.U8 => UInt8.ofBitVec x.bv) (hall i hi16 (Nat.zero_le _) hi)
      · intro heq i hi16 _ hi
        have hget := congrArg (fun l => l[i]?) heq
        simp only [List.getElem?_map, List.getElem?_take, hi, ↓reduceIte,
          List.getElem?_eq_getElem (by omega : i < a.addr.val.length),
          List.getElem?_eq_getElem (by omega : i < b.addr.val.length),
          Option.map_some, Option.some.injEq] at hget
        exact u8_ofBitVec_inj hget
    · intro _
      simp only [Dns.Endpoint.SameFamily, hw, List.length_map, List.length_take,
        a.addr.property, b.addr.property]
  · refine ⟨false, ?_, ?_, fun h => by cases h⟩
    · unfold Endpoint.same_addr; simp [hw]
    · constructor
      · intro h; cases h
      · intro heq
        have hlen := congrArg List.length heq
        simp only [List.length_map, List.length_take, a.addr.property, b.addr.property] at hlen
        cases ha : a.wide <;> cases hb : b.wide <;> simp [ha, hb] at hw hlen

/-- RFC 5452 9.2: `Config::usable_port` accepts `port` iff it lies in
`Dns.QueryPortRange` (53 or >= 1024) and is not excluded, so excluded ports are
unavailable (`Dns.PortExclusionsUnavailable`). -/
theorem usable_port_rfc {P X : Std.Usize} (cfg : Config P X) (port : Std.U16)
    (hx : cfg.excluded_count.val ≤ X.val) :
    ∃ r, Config.usable_port cfg port = ok r ∧
      (r = true ↔ Dns.QueryPortRange portOf(port) ∧
        portOf(port) ∉ (cfg.excluded.val.take cfg.excluded_count.val).map
          (fun p : Std.U16 => Fin.mk p.bv.toNat p.bv.isLt)) ∧
      Dns.PortExclusionsUnavailable
        ((cfg.excluded.val.take cfg.excluded_count.val).map
          (fun p : Std.U16 => Fin.mk p.bv.toNat p.bv.isLt))
        (fun p => ∀ q : Std.U16, portOf(q) = p → Config.usable_port cfg q = ok false) := by
  have hinst : ∀ (q x : Std.U16), ∃ b,
      table.PortIs.Insts.Fictionet_engine_dnsTableTestU16.test q x = ok b ∧
        (b = true ↔ x = q) := fun q x =>
    ⟨decide (x = q), by simp [table.PortIs.Insts.Fictionet_engine_dnsTableTestU16,
      table.PortIs.Insts.Fictionet_engine_dnsTableTestU16.test], by simp⟩
  obtain ⟨ex, hex, hexiff⟩ := table_any_loop_spec
    table.PortIs.Insts.Fictionet_engine_dnsTableTestU16 cfg.excluded cfg.excluded_count port
    (fun x => x = port) (hinst port) hx cfg.excluded_count.val 0#usize (by simp)
  have hmem : ∀ (q : Std.U16),
      (∃ (i : Nat) (hi : i < X.val), 0 ≤ i ∧ i < cfg.excluded_count.val ∧
        cfg.excluded.val[i]'(by rw [cfg.excluded.property]; exact hi) = q) ↔
      portOf(q) ∈ (cfg.excluded.val.take cfg.excluded_count.val).map
        (fun p : Std.U16 => Fin.mk p.bv.toNat p.bv.isLt) := by
    intro q
    constructor
    · rintro ⟨i, hiX, _, hi, hget⟩
      rw [List.mem_map]
      refine ⟨cfg.excluded.val[i]'(by rw [cfg.excluded.property]; exact hiX), ?_, by simp [hget]⟩
      rw [List.mem_iff_getElem]
      exact ⟨i, by simp [List.length_take, cfg.excluded.property]; omega, by simp⟩
    · intro hm
      rw [List.mem_map] at hm
      obtain ⟨p, hp, hpq⟩ := hm
      rw [List.mem_iff_getElem] at hp
      obtain ⟨i, hi, hpi⟩ := hp
      simp only [List.length_take, cfg.excluded.property] at hi
      have hic : i < cfg.excluded_count.val := by omega
      have hiX : i < X.val := by omega
      simp only [List.getElem_take] at hpi
      have hpq' : p = q := UScalar.eq_of_val_eq (congrArg Fin.val hpq)
      exact ⟨i, hiX, Nat.zero_le _, hic, by rw [hpi, hpq']⟩
  have hrun : ∀ (q : Std.U16),
      portOf(q) ∈ (cfg.excluded.val.take cfg.excluded_count.val).map
        (fun p : Std.U16 => Fin.mk p.bv.toNat p.bv.isLt) →
      Config.usable_port cfg q = ok false := by
    intro q hq
    obtain ⟨b, hb, hbiff⟩ := table_any_loop_spec
      table.PortIs.Insts.Fictionet_engine_dnsTableTestU16 cfg.excluded cfg.excluded_count q
      (fun x => x = q) (hinst q) hx cfg.excluded_count.val 0#usize (by simp)
    have hbtrue : b = true := hbiff.mpr ((hmem q).mpr hq)
    subst hbtrue
    unfold Config.usable_port
    by_cases hlow : q.val ≠ 53 ∧ q.val < 1024
    · simp [hlow.1, hlow.2]
    · simp only [table.any, hb, bind_ok]
      split_ifs <;> rfl
  by_cases hlow : port.val ≠ 53 ∧ port.val < 1024
  · refine ⟨false, ?_, ?_, fun p hp q hq => hrun q (hq ▸ hp)⟩
    · unfold Config.usable_port; simp [hlow.1, hlow.2]
    · constructor
      · intro hf; cases hf
      · rintro ⟨hrange, -⟩
        rcases hrange with h53 | hge
        · exact absurd h53 hlow.1
        · exact absurd hge (by change ¬ (1024 ≤ port.val); omega)
  · refine ⟨!ex, ?_, ?_, fun p hp q hq => hrun q (hq ▸ hp)⟩
    · unfold Config.usable_port
      have hcond : ¬ (port.val ≠ 53 ∧ port.val < 1024) := hlow
      have hite : ((port != 53#u16) && decide (port < 1024#u16)) = false := by
        rw [Bool.and_eq_false_iff]
        by_cases h53 : port.val = 53
        · left; simp [UScalar.eq_of_val_eq (by simpa using h53 : port.val = (53#u16).val)]
        · right; apply decide_eq_false; intro hlt; exact hcond ⟨h53, by scalar_tac⟩
      simp only [hite, Bool.false_eq_true, ↓reduceIte, table.any, hex, bind_ok]
      cases ex <;> rfl
    · have hrange : Dns.QueryPortRange portOf(port) := by
        by_cases h53 : port.val = 53
        · left; exact h53
        · right; change 1024 ≤ port.val; omega
      constructor
      · intro hne
        have hexF : ex = false := by cases ex <;> simp_all
        refine ⟨hrange, fun hm => ?_⟩
        have := hexiff.mpr ((hmem port).mpr hm)
        rw [hexF] at this; cases this
      · rintro ⟨-, hnm⟩
        cases hex' : ex with
        | false => rfl
        | true =>
          exact absurd ((hmem port).mp (hexiff.mp hex')) hnm

/-- RFC 1035 4.2.1 and 7.2: `Config::udp_delay` computes `max(udp_minimum,
predicted + (predicted + 1) / 2)`, meeting `Dns.Resolver.TimeoutOk` for every
prediction below `CLOCK_LIMIT`. -/
theorem udp_delay_rfc {P X : Std.Usize} (cfg : Config P X) (predicted : Std.U64)
    (hp : predicted.val < CLOCK_LIMIT.val) :
    ∃ d, Config.udp_delay cfg predicted = ok d ∧
      Dns.Resolver.TimeoutOk cfg.udp_minimum.val predicted.val d.val := by
  have hcl : CLOCK_LIMIT.val = 4611686018427387904 := by simp [CLOCK_LIMIT]
  obtain ⟨i, hi, hiv⟩ := u64_add_ok predicted 1#u64 (by rw [U64.max_eq]; simp; omega)
  obtain ⟨i1, hi1, hi1v⟩ := u64_div_ok i 2#u64 (by decide)
  obtain ⟨w, hw, hwv⟩ := u64_add_ok predicted i1 (by
    rw [U64.max_eq]; simp at hiv hi1v; omega)
  have hcast : (UScalar.cast .U64 cfg.udp_minimum).val = cfg.udp_minimum.val := by scalar_tac
  have hwv' : w.val = predicted.val + (predicted.val + 1) / 2 := by
    simp at hiv hi1v hwv; omega
  by_cases hlt : w.val < cfg.udp_minimum.val
  · refine ⟨UScalar.cast .U64 cfg.udp_minimum, ?_, ?_⟩
    · have hlt' : w < UScalar.cast .U64 cfg.udp_minimum := by scalar_tac
      unfold Config.udp_delay; simp only [hi, hi1, hw, lift, bind_ok, hlt', ↓reduceIte]
    · rw [hcast]
      unfold Dns.Resolver.TimeoutOk
      omega
  · refine ⟨w, ?_, ?_⟩
    · have hge' : ¬ (w < UScalar.cast .U64 cfg.udp_minimum) := by scalar_tac
      unfold Config.udp_delay; simp only [hi, hi1, hw, lift, bind_ok, hge', ↓reduceIte]
    · unfold Dns.Resolver.TimeoutOk
      omega

/-- RFC 1035 4.2.1, 7.1, 7.2, RFC 6891 6.2.3, RFC 791 3.1, RFC 8200 3:
whenever `Dns::new` accepts a configuration, its retransmission minimum meets
`MinIntervalOk`, its no-history RTT meets `NoHistoryRttOk`, its UDP payload
offer is at least 512 octets, its work and retry limits are positive, and
every configured source and listener endpoint meets `Dns.Endpoint.Valid`. -/
theorem new_config_rfc {B : Type} {L S A C Q P X : Std.Usize}
    (cfg : Config P X) (eng : Dns B L S A C Q P X)
    (hnew : Dns.new B L S A C Q cfg = ok (some eng)) :
    Dns.Resolver.MinIntervalOk .millisecond cfg.udp_minimum.val ∧
    Dns.Resolver.NoHistoryRttOk .millisecond cfg.no_history.val ∧
    512 ≤ cfg.udp_receive.val ∧
    0 < cfg.work_limit.val ∧
    0 < cfg.retry_limit.val ∧
    (∀ i (hi : i < P.val), i < cfg.source_count.val →
      Dns.Endpoint.Valid epOf(cfg.sources.val[i]'(by rw [cfg.sources.property]; exact hi))) ∧
    (∀ i (hi : i < P.val), i < cfg.listener_count.val →
      Dns.Endpoint.Valid epOf(cfg.listeners.val[i]'(by rw [cfg.listeners.property]; exact hi))) := by
  have hnone : ∀ {α : Type _} {x : α}, ok (none : Option α) ≠ ok (some x) := fun h => by
    rw [ok.injEq] at h; cases h
  have hfalse : ok false ≠ ok true := fun h => by rw [ok.injEq] at h; cases h
  unfold Dns.new at hnew
  simp only [lift, bind_ok] at hnew
  by_cases h1 : ((decide (cfg.work_limit = 0#u32) || decide (cfg.max_retained = 0#u64)) ||
      decide (cfg.udp_receive < 512#u16)) = true
  · simp only [h1, ↓reduceIte] at hnew; exact absurd hnew hnone
  simp only [h1, Bool.false_eq_true, ↓reduceIte] at hnew
  simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at h1
  obtain ⟨⟨hwl, -⟩, hudp⟩ := h1
  have hwl_pos : 0 < cfg.work_limit.val := by
    have : cfg.work_limit.val ≠ 0 := fun h => hwl (UScalar.eq_of_val_eq h)
    omega
  have hudp_ge : 512 ≤ cfg.udp_receive.val := by scalar_tac
  by_cases h2 : (decide (cfg.max_lookups = 0#u32) ||
      decide (UScalar.cast .U64 cfg.max_lookups > UScalar.cast .U64 L)) = true
  · simp only [h2, ↓reduceIte] at hnew; exact absurd hnew hnone
  simp only [h2, Bool.false_eq_true, ↓reduceIte] at hnew
  by_cases h3 : (decide (cfg.max_retained > UScalar.cast .U64 C) ||
      decide (cfg.max_retained > UScalar.cast .U64 Q)) = true
  · simp only [h3, ↓reduceIte] at hnew; exact absurd hnew hnone
  simp only [h3, Bool.false_eq_true, ↓reduceIte] at hnew
  by_cases h4 : (decide (S > 64#usize) ||
      decide (UScalar.cast .U64 cfg.work_limit > UScalar.cast .U64 A)) = true
  · simp only [h4, ↓reduceIte] at hnew; exact absurd hnew hnone
  simp only [h4, Bool.false_eq_true, ↓reduceIte] at hnew
  by_cases hmin : (decide (cfg.udp_minimum < 2000#u32) ||
      decide (cfg.udp_minimum > 5000#u32)) = true
  · simp only [hmin, ↓reduceIte] at hnew; exact absurd hnew hnone
  simp only [hmin, Bool.false_eq_true, ↓reduceIte] at hnew
  simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hmin
  have hmin_ok : Dns.Resolver.MinIntervalOk .millisecond cfg.udp_minimum.val := by
    have hlo : 2000 ≤ cfg.udp_minimum.val := by scalar_tac
    have hhi : cfg.udp_minimum.val ≤ 5000 := by scalar_tac
    exact ⟨by simp [TimersSpec.TickRate.s, TimersSpec.TickRate.millisecond]; omega,
           by simp [TimersSpec.TickRate.s, TimersSpec.TickRate.millisecond]; omega⟩
  by_cases hnh : (decide (cfg.no_history < 5000#u32) ||
      decide (cfg.no_history > 10000#u32)) = true
  · simp only [hnh, ↓reduceIte] at hnew; exact absurd hnew hnone
  simp only [hnh, Bool.false_eq_true, ↓reduceIte] at hnew
  simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hnh
  have hnh_ok : Dns.Resolver.NoHistoryRttOk .millisecond cfg.no_history.val := by
    have hlo : 5000 ≤ cfg.no_history.val := by scalar_tac
    have hhi : cfg.no_history.val ≤ 10000 := by scalar_tac
    exact ⟨by omega,
           by simp [TimersSpec.TickRate.s, TimersSpec.TickRate.millisecond]; omega⟩
  by_cases hret : ((decide (cfg.retry_limit = 0#u32) || decide (cfg.tcp_wait = 0#u64)) ||
      decide (cfg.tcp_wait >= CLOCK_LIMIT)) = true
  · simp only [hret, ↓reduceIte] at hnew; exact absurd hnew hnone
  simp only [hret, Bool.false_eq_true, ↓reduceIte] at hnew
  simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hret
  have hret_pos : 0 < cfg.retry_limit.val := by
    have : cfg.retry_limit.val ≠ 0 := fun h => hret.1.1 (UScalar.eq_of_val_eq h)
    omega
  by_cases hsc : (decide (cfg.source_count > P) || decide (cfg.excluded_count > X)) = true
  · simp only [hsc, ↓reduceIte] at hnew; exact absurd hnew hnone
  simp only [hsc, Bool.false_eq_true, ↓reduceIte] at hnew
  simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hsc
  have hsc_le : cfg.source_count.val ≤ P.val := by scalar_tac
  by_cases hhp : (decide (UScalar.cast .U64 L >= HIGH_PORTS) ||
      decide (UScalar.cast .U64 cfg.excluded_count >= HIGH_PORTS)) = true
  · simp only [hhp, ↓reduceIte] at hnew; exact absurd hnew hnone
  simp only [hhp, Bool.false_eq_true, ↓reduceIte] at hnew
  obtain ⟨inf, hmul, hnew⟩ := bind_eq_ok hnew
  obtain ⟨tot, hadd, hnew⟩ := bind_eq_ok hnew
  by_cases hhp2 : tot >= HIGH_PORTS
  · simp only [hhp2, ↓reduceIte] at hnew; exact absurd hnew hnone
  simp only [hhp2, ↓reduceIte] at hnew
  by_cases hlc : (decide (cfg.listener_count > P) || decide (cfg.unicast_count > P)) = true
  · simp only [hlc, ↓reduceIte] at hnew; exact absurd hnew hnone
  simp only [hlc, Bool.false_eq_true, ↓reduceIte] at hnew
  simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hlc
  have hlc_le : cfg.listener_count.val ≤ P.val := by scalar_tac
  by_cases hsh : ((decide (cfg.server_hold_ms = 0#u64) || decide (cfg.server_hold_ms >= CLOCK_LIMIT)) ||
      decide (cfg.held_max = 0#u32)) = true
  · simp only [hsh, ↓reduceIte] at hnew; exact absurd hnew hnone
  simp only [hsh, Bool.false_eq_true, ↓reduceIte] at hnew
  obtain ⟨tv, htv, hnew⟩ := bind_eq_ok hnew
  cases tv with
  | false => exact absurd hnew hnone
  | true =>
    have hinst0 : ∀ x : Endpoint, ∃ b,
        table.OnPort.Insts.Fictionet_engine_dnsTableTestEndpoint.test 0#u16 x = ok b ∧
          (b = true ↔ x.port = 0#u16) := fun x =>
      ⟨decide (x.port = 0#u16), by
        simp [table.OnPort.Insts.Fictionet_engine_dnsTableTestEndpoint,
          table.OnPort.Insts.Fictionet_engine_dnsTableTestEndpoint.test], by simp⟩
    obtain ⟨bs, hbs, hbsiff⟩ := table_any_loop_spec
      table.OnPort.Insts.Fictionet_engine_dnsTableTestEndpoint cfg.sources cfg.source_count
      0#u16 (fun x => x.port = 0#u16) hinst0 hsc_le cfg.source_count.val 0#usize (by simp)
    obtain ⟨bl, hbl, hbliff⟩ := table_any_loop_spec
      table.OnPort.Insts.Fictionet_engine_dnsTableTestEndpoint cfg.listeners
      cfg.listener_count 0#u16 (fun x => x.port = 0#u16) hinst0 hlc_le
      cfg.listener_count.val 0#usize (by simp)
    unfold Config.tables_valid at htv
    simp only [table.any, hbs, bind_ok] at htv
    cases bs with
    | true => exact absurd htv hfalse
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at htv
      obtain ⟨bf, hf, htv⟩ := bind_eq_ok htv
      cases bf with
      | true => exact absurd htv hfalse
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, hbl, bind_ok] at htv
        cases bl with
        | true => exact absurd htv hfalse
        | false =>
          refine ⟨hmin_ok, hnh_ok, hudp_ge, hwl_pos, hret_pos, ?_, ?_⟩
          · intro i hiP hi
            set e := cfg.sources.val[i]'(by rw [cfg.sources.property]; exact hiP)
            have hne : e.port ≠ 0#u16 := fun hz =>
              absurd (hbsiff.mpr ⟨i, hiP, Nat.zero_le _, hi, hz⟩) (by decide)
            have hpos : 0 < e.port.val := by
              have : e.port.val ≠ 0 := fun h => hne (UScalar.eq_of_val_eq h)
              omega
            refine ⟨?_, hpos⟩
            cases e.wide with
            | false => left; simp [List.length_map, List.length_take, e.addr.property]
            | true => right; simp [List.length_map, List.length_take, e.addr.property]
          · intro i hiP hi
            set e := cfg.listeners.val[i]'(by rw [cfg.listeners.property]; exact hiP)
            have hne : e.port ≠ 0#u16 := fun hz =>
              absurd (hbliff.mpr ⟨i, hiP, Nat.zero_le _, hi, hz⟩) (by decide)
            have hpos : 0 < e.port.val := by
              have : e.port.val ≠ 0 := fun h => hne (UScalar.eq_of_val_eq h)
              omega
            refine ⟨?_, hpos⟩
            cases e.wide with
            | false => left; simp [List.length_map, List.length_take, e.addr.property]
            | true => right; simp [List.length_map, List.length_take, e.addr.property]

end DnsEngineConfig
