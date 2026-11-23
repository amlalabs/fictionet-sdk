import FictionetEngineDns
import DnsEngineConfig
import DnsProtoSpec
import Queue

/-! # DNS engine server side against `rfc/dns`

Every top theorem connects the Aeneas translation of `engines/dns/src/server.rs`,
`engines/dns/src/message.rs` and `engines/dns/src/tick.rs` directly to
`DnsProtoSpec` (RFC 1035 4.1.1/4.2.1, RFC 2181 4.1/4.2, RFC 6891 6.1.3/6.2.4/7,
RFC 7766 6.2.1.1/6.2.3/8, RFC 9619 4).

* `reply_route_udp_rfc`: `server::Dns::reply_route` on UDP produces a reply route
  meeting `Dns.UdpReplyAddressing` (RFC 2181 4.1, 4.2).
* `server_size_ok_rfc`: `server::Dns::server_size_ok` enforces 512 octets without
  OPT (RFC 1035 4.2.1), `udp_receive` with OPT (RFC 6891 6.2.4, `Dns.UdpRequestFits`),
  and `Dns.tcpMessageLimit` (65535) over TCP (RFC 7766 8).
* `immediate_error_overflow_rfc`: `message::Message::immediate_error` returns
  FORMERR (1) on every standard query with `QDCOUNT > 1` (`Dns.StandardQuestionOverflow`
  / `Dns.StandardQuestionError`, RFC 9619 4).
* `close_if_idle_rfc`: `tick::Dns::close_if_idle` only closes a TCP connection
  when `wake::Dns::outstanding` is false (no queued outputs, held questions, or
  in-flight transmissions: `Dns.ClientSessionIdle`, RFC 7766 6.2.3). -/

open Aeneas Aeneas.Std Result fictionet_engine_dns

namespace DnsEngineServer

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

local macro "epOf(" e:term ")" : term =>
  `(Dns.Endpoint.mk
    ((($e).addr.val.take (if ($e).wide then 16 else 4)).map (fun b : Std.U8 => UInt8.ofBitVec b.bv))
    (Fin.mk ($e).port.bv.toNat ($e).port.bv.isLt))

local macro "addrOf(" a:term ")" : term =>
  `(((($a).addr.val.take (if ($a).wide then 16 else 4)).map (fun b : Std.U8 => UInt8.ofBitVec b.bv) : Dns.Bytes))

private theorem ok_of_spec {α : Type _} {m : Result α} {P : α → Prop} (h : m ⦃ P ⦄) :
    ∃ v, m = ok v ∧ P v := by
  cases m <;> simp_all

private theorem bind_eq_ok {α : Type u} {β : Type v} {m : Result α} {f : α → Result β} {y : β}
    (h : Aeneas.Std.bind m f = ok y) : ∃ x, m = ok x ∧ f x = ok y := by
  cases hm : m with
  | ret x => rw [hm, bind_ok] at h; exact ⟨x, rfl, h⟩
  | vis e k =>
    rw [hm, bind_vis] at h
    have h1 : (ok y : Result β) ⦃ fun _ => True ⦄ := by simp
    rw [← h] at h1; simp at h1
  | div =>
    rw [hm, bind_div] at h
    have h1 : (ok y : Result β) ⦃ fun _ => True ⦄ := by simp
    rw [← h] at h1; simp at h1

private theorem usize_add_ok (a b : Std.Usize) (h : a.val + b.val ≤ Usize.max) :
    ∃ z : Std.Usize, a + b = ok z ∧ z.val = a.val + b.val := by
  obtain ⟨z, hz, hzv⟩ := ok_of_spec (UScalar.add_spec (x := a) (y := b) (by scalar_tac))
  exact ⟨z, hz, by simpa using hzv⟩

private theorem usize_sub_ok (a b : Std.Usize) (h : b.val ≤ a.val) :
    ∃ z : Std.Usize, a - b = ok z ∧ z.val = a.val - b.val := by
  obtain ⟨z, hz, hzv⟩ := ok_of_spec (UScalar.sub_spec (x := a) (y := b) (by scalar_tac))
  exact ⟨z, hz, by simpa using hzv.1⟩

private theorem is_unicast_spec {P X : Std.Usize} (cfg : Config P X) (ep : Endpoint)
    (huc : cfg.unicast_count.val ≤ P.val) :
    ∃ b, Config.is_unicast cfg ep = ok b ∧
      (b = true ↔ epOf(ep).addr ∈ (cfg.unicast.val.take cfg.unicast_count.val).map
        (fun a : Address => addrOf(a))) := by
  have hinst : ∀ a : Address, ∃ r,
      table.AddressOf.Insts.Fictionet_engine_dnsTableTestAddress.test ep a = ok r ∧
        (r = true ↔ addrOf(a) = epOf(ep).addr) := by
    intro a
    obtain ⟨r, hr, hiff, -⟩ := DnsEngineConfig.endpoint_same_addr_rfc
      { addr := a.addr, wide := a.wide, port := 0#u16 } ep
    exact ⟨r, by simp [table.AddressOf.Insts.Fictionet_engine_dnsTableTestAddress,
      table.AddressOf.Insts.Fictionet_engine_dnsTableTestAddress.test, Address.is_of, hr], hiff⟩
  have hloop : ∀ (k : Nat) (at_ : Std.Usize), at_.val + k = cfg.unicast_count.val →
      ∃ r, table.any_loop table.AddressOf.Insts.Fictionet_engine_dnsTableTestAddress
        cfg.unicast cfg.unicast_count ep at_ = ok r ∧
        (r = true ↔ ∃ (i : Nat) (hi : i < P.val), at_.val ≤ i ∧ i < cfg.unicast_count.val ∧
          addrOf(cfg.unicast.val[i]'(by rw [cfg.unicast.property]; exact hi)) = epOf(ep).addr) := by
    intro k
    induction k with
    | zero =>
      intro at_ hk
      have hge : ¬ (at_ < cfg.unicast_count) := by scalar_tac
      refine ⟨false, by unfold table.any_loop; simp [hge], ?_⟩
      constructor
      · intro h; cases h
      · rintro ⟨i, _, h1, h2, _⟩; omega
    | succ k ih =>
      intro at_ hk
      have hlt : at_ < cfg.unicast_count := by scalar_tac
      have hltP : at_ < P := by scalar_tac
      have hltPv : at_.val < P.val := by scalar_tac
      have hidx : Array.index_usize cfg.unicast at_ =
          ok (cfg.unicast.val[at_.val]'(by rw [cfg.unicast.property]; exact hltPv)) := by
        simp [Array.index_usize, Slice.index_usize,
          List.getElem?_eq_getElem (by rw [cfg.unicast.property]; exact hltPv)]
      obtain ⟨b, hb, hbiff⟩ := hinst (cfg.unicast.val[at_.val]'(by rw [cfg.unicast.property]; exact hltPv))
      cases b with
      | true =>
        refine ⟨true, by unfold table.any_loop; simp [hlt, hltP, hidx, hb],
          ⟨fun _ => ⟨at_.val, hltPv, le_refl _, by omega, hbiff.mp rfl⟩, fun _ => rfl⟩⟩
      | false =>
        obtain ⟨at1, hat1, hat1v⟩ := usize_add_ok at_ 1#usize (by scalar_tac)
        obtain ⟨r, hr, hiff⟩ := ih at1 (by simp at hat1v; omega)
        refine ⟨r, by unfold table.any_loop; simp [hlt, hltP, hidx, hb, hat1, hr], ?_⟩
        rw [hiff]
        constructor
        · rintro ⟨i, hi, h1, h2, heq⟩
          exact ⟨i, hi, by simp at hat1v; omega, h2, heq⟩
        · rintro ⟨i, hi, h1, h2, heq⟩
          by_cases hia : i = at_.val
          · subst hia; exact absurd (hbiff.mpr heq) (by decide)
          · exact ⟨i, hi, by simp at hat1v; omega, h2, heq⟩
  obtain ⟨r, hr, hiff⟩ := hloop cfg.unicast_count.val 0#usize (by simp)
  refine ⟨r, by unfold Config.is_unicast table.any; exact hr, ?_⟩
  rw [hiff]
  constructor
  · rintro ⟨i, hiP, _, hi, heq⟩
    rw [List.mem_map]
    refine ⟨cfg.unicast.val[i]'(by rw [cfg.unicast.property]; exact hiP), ?_, heq⟩
    rw [List.mem_iff_getElem]
    exact ⟨i, by simp [List.length_take, cfg.unicast.property]; omega, by simp [List.getElem_take]⟩
  · intro hm
    rw [List.mem_map] at hm
    obtain ⟨a, ha, haeq⟩ := hm
    rw [List.mem_iff_getElem] at ha
    obtain ⟨i, hi, hget⟩ := ha
    simp only [List.length_take, cfg.unicast.property] at hi
    have hic : i < cfg.unicast_count.val := by omega
    have hiP : i < P.val := by omega
    simp only [List.getElem_take] at hget
    exact ⟨i, hiP, Nat.zero_le _, hic, by rw [hget]; exact haeq⟩

private theorem reply_address_loop_spec {P X : Std.Usize} (cfg : Config P X) (remote : Endpoint)
    (huc : cfg.unicast_count.val ≤ P.val) (hpos : 0 < cfg.unicast_count.val) :
    ∀ (k : Nat) (at_ : Std.Usize), at_.val + k = cfg.unicast_count.val →
      ∃ a, Config.reply_address_loop cfg remote at_ = ok (some a) ∧
        addrOf(a) ∈ (cfg.unicast.val.take cfg.unicast_count.val).map (fun x : Address => addrOf(x)) := by
  intro k
  induction k with
  | zero =>
    intro at_ hk
    have hge : ¬ (at_ < cfg.unicast_count) := by scalar_tac
    have h0uc : cfg.unicast_count > 0#usize := by scalar_tac
    have h0P : 0#usize < P := by scalar_tac
    have h0Pv : 0 < P.val := by omega
    have hidx0 : Array.index_usize cfg.unicast 0#usize =
        ok (cfg.unicast.val[0]'(by rw [cfg.unicast.property]; exact h0Pv)) := by
      simp [Array.index_usize, Slice.index_usize,
        List.getElem?_eq_getElem (by rw [cfg.unicast.property]; exact h0Pv)]
    refine ⟨cfg.unicast.val[0]'(by rw [cfg.unicast.property]; exact h0Pv), ?_, ?_⟩
    · unfold Config.reply_address_loop; simp [hge, h0uc, h0P, hidx0]
    · rw [List.mem_map]
      refine ⟨cfg.unicast.val[0]'(by rw [cfg.unicast.property]; exact h0Pv), ?_, rfl⟩
      rw [List.mem_iff_getElem]
      exact ⟨0, by simp [List.length_take, cfg.unicast.property]; omega, by simp [List.getElem_take]⟩
  | succ k ih =>
    intro at_ hk
    have hlt : at_ < cfg.unicast_count := by scalar_tac
    have hltP : at_ < P := by scalar_tac
    have hltPv : at_.val < P.val := by scalar_tac
    have hidx : Array.index_usize cfg.unicast at_ =
        ok (cfg.unicast.val[at_.val]'(by rw [cfg.unicast.property]; exact hltPv)) := by
      simp [Array.index_usize, Slice.index_usize,
        List.getElem?_eq_getElem (by rw [cfg.unicast.property]; exact hltPv)]
    by_cases hw : (cfg.unicast.val[at_.val]'(by rw [cfg.unicast.property]; exact hltPv)).wide = remote.wide
    · refine ⟨cfg.unicast.val[at_.val]'(by rw [cfg.unicast.property]; exact hltPv), ?_, ?_⟩
      · unfold Config.reply_address_loop; simp [hlt, hltP, hidx, hw]
      · rw [List.mem_map]
        refine ⟨cfg.unicast.val[at_.val]'(by rw [cfg.unicast.property]; exact hltPv), ?_, rfl⟩
        rw [List.mem_iff_getElem]
        exact ⟨at_.val, by simp [List.length_take, cfg.unicast.property]; omega, by simp [List.getElem_take]⟩
    · obtain ⟨at1, hat1, hat1v⟩ := usize_add_ok at_ 1#usize (by scalar_tac)
      obtain ⟨a, ha, hmem⟩ := ih at1 (by simp at hat1v; omega)
      refine ⟨a, ?_, hmem⟩
      unfold Config.reply_address_loop; simp [hlt, hltP, hidx, hw, hat1, ha]

/-- RFC 2181 4.1 and 4.2: on a UDP datagram from `remote` to `local_`, when the
host has at least one configured unicast address, `server::Dns::reply_route`
produces a UDP reply route meeting `Dns.UdpReplyAddressing`: it replies to
`remote`, from `local_`'s port, using `local_`'s address when it is a legal
unicast address and otherwise a configured unicast address of the host. -/
theorem reply_route_udp_rfc {B : Type} {L S A C Q P X : Std.Usize}
    (self : Dns B L S A C Q P X) (local_ remote : Endpoint)
    (huc : self.config.unicast_count.val ≤ P.val)
    (hpos : 0 < self.config.unicast_count.val) :
    ∃ rLocal, server.Dns.reply_route self (.Udp local_ remote) = ok (some (.Udp rLocal remote)) ∧
      Dns.UdpReplyAddressing
        (fun a => a ∈ (self.config.unicast.val.take self.config.unicast_count.val).map
          (fun x : Address => addrOf(x)))
        ((self.config.unicast.val.take self.config.unicast_count.val).map
          (fun x : Address => addrOf(x)))
        epOf(remote) epOf(local_) epOf(rLocal) epOf(remote) := by
  obtain ⟨bu, hbu, hbu_iff⟩ := is_unicast_spec self.config local_ huc
  cases bu with
  | true =>
    refine ⟨local_, ?_, ?_⟩
    · unfold server.Dns.reply_route; simp [hbu]
    · exact ⟨rfl, hbu_iff.mp rfl, Or.inl rfl, rfl⟩
  | false =>
    obtain ⟨a, ha, hmem⟩ := reply_address_loop_spec self.config remote huc hpos
      self.config.unicast_count.val 0#usize (by simp)
    refine ⟨{ local_ with addr := a.addr, wide := a.wide }, ?_, ?_⟩
    · unfold server.Dns.reply_route Config.reply_address; simp [hbu, ha]
    · refine ⟨rfl, hmem, Or.inr ⟨fun hm => ?_, hmem⟩, rfl⟩
      have := hbu_iff.mpr hm; cases this

/-- RFC 1035 4.2.1, RFC 6891 6.2.4, RFC 7766 8: `server::Dns::server_size_ok`
accepts a query of `size` octets iff:
* over TCP: `size ≤ Dns.tcpMessageLimit` (65535);
* over UDP without OPT: `size ≤ 512`;
* over UDP with OPT: `size ≤ udp_receive` (matching `Dns.UdpRequestFits` when
  `udp_receive ≤ Dns.udpMaxPayload`). -/
theorem server_size_ok_rfc {B : Type} {L S A C Q P X R : Std.Usize}
    (octInst : message.Octets B) (self : Dns B L S A C Q P X)
    (route : Route) (msg : message.Message B R) (size : Std.Usize)
    (hasOpt : Bool) (hopt : message.Message.has_opt octInst msg = ok hasOpt)
    (hrec : self.config.udp_receive.val ≤ Dns.udpMaxPayload) :
    ∃ ok_, server.Dns.server_size_ok octInst self route msg size = ok ok_ ∧
      match route with
      | .Tcp _ => ok_ = true ↔ size.val ≤ Dns.tcpMessageLimit
      | .Udp _ _ =>
          (hasOpt = false → (ok_ = true ↔ size.val ≤ 512)) ∧
          (hasOpt = true → (ok_ = true ↔ size.val ≤ self.config.udp_receive.val) ∧
            (ok_ = true → ∀ b : Dns.Bytes, b.length = size.val →
              Dns.UdpRequestFits (some self.config.udp_receive.val) b)) := by
  unfold server.Dns.server_size_ok
  cases route with
  | Tcp key =>
    refine ⟨decide (size <= 65535#usize), rfl, ?_⟩
    simp only [decide_eq_true_eq, Dns.tcpMessageLimit]
    constructor <;> intro h <;> scalar_tac
  | Udp loc rem =>
    simp only [hopt, bind_tc_ok]
    cases hasOpt with
    | false =>
      refine ⟨decide (size <= 512#usize), by simp, ?_, fun h => by cases h⟩
      intro _
      simp only [decide_eq_true_eq]
      constructor <;> intro h <;> scalar_tac
    | true =>
      have hcast : (UScalar.cast .Usize self.config.udp_receive).val = self.config.udp_receive.val := by scalar_tac
      refine ⟨decide (size <= UScalar.cast .Usize self.config.udp_receive), by simp [lift, bind_ok], ?_, ?_⟩
      · intro h; cases h
      · intro _
        constructor
        · simp only [decide_eq_true_eq]
          constructor <;> intro h <;> scalar_tac
        · intro hdec b hb
          have hle : size.val ≤ self.config.udp_receive.val := by
            have := of_decide_eq_true hdec; scalar_tac
          right
          exact ⟨self.config.udp_receive.val, rfl, by omega⟩

/-- RFC 9619 4: `message::Message::immediate_error` returns exactly `some 1`
(FORMERR) for every standard query (`OPCODE = 0`) with more than one question
(`Dns.StandardQuestionOverflow`), before any EDNS version check, meeting
`Dns.StandardQuestionError`. -/
theorem immediate_error_overflow_rfc {B : Type} {R : Std.Usize}
    (octInst : message.Octets B) (msg : message.Message B R)
    (bytes : Slice Std.U8) (q : Dns.Message)
    (hoct : octInst.octets msg.octets = ok bytes)
    (hlen : 12 ≤ bytes.length)
    (hop : q.header.opcode.val = (bytes.val[2]'(by change 2 < bytes.length; omega)).val / 8 % 16)
    (hqd : q.question.length = Dns.be16 (bytes.val.map (fun b : Std.U8 => UInt8.ofBitVec b.bv)) 4)
    (hov : Dns.StandardQuestionOverflow q) :
    message.Message.immediate_error octInst msg = ok (some 1#u16) ∧
      (∀ r : Dns.Message, r.rcode = (1#u16).val → Dns.StandardQuestionError q r) := by
  have h2lt : 2 < bytes.val.length := by change 2 < bytes.length; omega
  have h4lt : 4 < bytes.val.length := by change 4 < bytes.length; omega
  have h5lt : 5 < bytes.val.length := by change 5 < bytes.length; omega
  have hoct2 : message.octet bytes 2#usize = ok (bytes.val[2]'h2lt) := by
    unfold message.octet
    have hlt : 2#usize < Slice.len bytes := by scalar_tac
    simp [hlt, Slice.index_usize, List.getElem?_eq_getElem (by simpa using h2lt)]
  have hoct4 : message.octet bytes 4#usize = ok (bytes.val[4]'h4lt) := by
    unfold message.octet
    have hlt : 4#usize < Slice.len bytes := by scalar_tac
    simp [hlt, Slice.index_usize, List.getElem?_eq_getElem (by simpa using h4lt)]
  have hoct5 : message.octet bytes 5#usize = ok (bytes.val[5]'h5lt) := by
    unfold message.octet
    have hlt : 5#usize < Slice.len bytes := by scalar_tac
    simp [hlt, Slice.index_usize, List.getElem?_eq_getElem (by simpa using h5lt)]
  have hop0 : message.Message.opcode octInst msg = ok 0#u8 := by
    unfold message.Message.opcode
    obtain ⟨sh, hshr, hshv0, -⟩ := ok_of_spec
      (UScalar.ShiftRight_IScalar_spec (x := bytes.val[2]'h2lt) (y := 3#i32) (by decide) (by decide))
    have hshv : sh.val = (bytes.val[2]'h2lt).val / 8 := by
      simpa [Nat.shiftRight_eq_div_pow] using hshv0
    simp only [hoct, bind_ok, hoct2, hshr, lift]
    congr 1
    apply UScalar.eq_of_val_eq
    rw [UScalar.val_and, show (15#u8).val = 15 from rfl, hshv,
      show (15 : Nat) = 2 ^ 4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
    have h0 : (bytes.val[2]'h2lt).val / 8 % 16 = 0 := by rw [← hop]; exact hov.1
    simpa using h0
  have hbe_val : Dns.be16 (bytes.val.map (fun b : Std.U8 => UInt8.ofBitVec b.bv)) 4 =
      (bytes.val[4]'h4lt).val * 256 + (bytes.val[5]'h5lt).val := by
    have hslice : Dns.slice (bytes.val.map (fun b : Std.U8 => UInt8.ofBitVec b.bv)) 4 2 =
        [UInt8.ofBitVec (bytes.val[4]'h4lt).bv, UInt8.ofBitVec (bytes.val[5]'h5lt).bv] := by
      simp [Dns.slice]
      have hdrop : (bytes.val.drop 4).take 2 = [bytes.val[4]'h4lt, bytes.val[5]'h5lt] := by
        rw [List.drop_eq_getElem_cons h4lt, List.take_succ_cons,
          List.drop_eq_getElem_cons h5lt, List.take_succ_cons, List.take_zero]
      rw [← List.map_drop, ← List.map_take, hdrop]; rfl
    rw [Dns.be16, hslice, Dns.beNat]
    simp [List.foldl]
  have h41 : (4#usize) + 1#usize = ok 5#usize := by
    obtain ⟨z, hz, hzv⟩ := usize_add_ok 4#usize 1#usize (by scalar_tac)
    have : z = 5#usize := UScalar.eq_of_val_eq (by simpa using hzv)
    rwa [← this]
  have hqc : ∃ qd, message.Message.question_count octInst msg = ok qd ∧
      qd.val = (bytes.val[4]'h4lt).val * 256 + (bytes.val[5]'h5lt).val := by
    unfold message.Message.question_count message.be16
    obtain ⟨hi, hshl, hhiv0, -⟩ := ok_of_spec (UScalar.ShiftLeft_IScalar_spec
      (x := UScalar.cast .U16 (bytes.val[4]'h4lt)) (y := 8#i32) (size := UScalar.size .U16)
      (by decide) (by decide) rfl)
    have hb4 : (bytes.val[4]'h4lt).val < 256 := by scalar_tac
    have hb5 : (bytes.val[5]'h5lt).val < 256 := by scalar_tac
    have hcast4 : (UScalar.cast .U16 (bytes.val[4]'h4lt)).val = (bytes.val[4]'h4lt).val := by scalar_tac
    have hcast5 : (UScalar.cast .U16 (bytes.val[5]'h5lt)).val = (bytes.val[5]'h5lt).val := by scalar_tac
    have hhiv : hi.val = (bytes.val[4]'h4lt).val * 256 := by
      rw [hcast4, Nat.shiftLeft_eq] at hhiv0
      have hsize : UScalar.size .U16 = 65536 := by rw [UScalar.size_def]; decide
      rw [hsize, show (8#i32).toNat = 8 by decide] at hhiv0
      rw [hhiv0, show (2 : Nat) ^ 8 = 256 from rfl]
      exact Nat.mod_eq_of_lt (by omega)
    refine ⟨hi ||| UScalar.cast .U16 (bytes.val[5]'h5lt), by simp [hoct, hoct4, lift, bind_ok, h41, hoct5, hshl], ?_⟩
    rw [UScalar.val_or, hhiv, hcast5]
    have hshift : (bytes.val[4]'h4lt).val * 256 = (bytes.val[4]'h4lt).val <<< 8 := by
      rw [Nat.shiftLeft_eq]
    rw [hshift, ← Nat.shiftLeft_add_eq_or_of_lt hb5, Nat.shiftLeft_eq]
  obtain ⟨qd, hqd_ok, hqdv⟩ := hqc
  have hgt1v : 1 < qd.val := by have := hov.2; omega
  have hgt1 : qd > 1#u16 := by scalar_tac
  refine ⟨?_, fun r hrc _ => hrc⟩
  unfold message.Message.immediate_error
  simp [hop0, hqd_ok, hgt1, hgt1v, bind_ok]

/-- RFC 9619 4: end-to-end on `server::Dns::serve_query`, a standard query with
`QDCOUNT > 1` (`Dns.StandardQuestionOverflow`) on a listening, size-accepted route
with a valid reply route enqueues `Queued.Respond repRoute (Origin.Query msg.octets 1)`
with rcode `1 = Dns.Rcode.formErr` (`Dns.StandardQuestionError`). -/
theorem serve_query_overflow_rfc {B : Type} {L S A C Q P X R : Std.Usize}
    (octInst : message.Octets B) (self : Dns B L S A C Q P X)
    (route repRoute : Route) (msg : message.Message B R) (size : Std.Usize)
    (bytes : Slice Std.U8) (q : Dns.Message) (outXs : List (Queued B))
    (hoct : octInst.octets msg.octets = ok bytes)
    (hlen : 12 ≤ bytes.length)
    (hop : q.header.opcode.val = (bytes.val[2]'(by change 2 < bytes.length; omega)).val / 8 % 16)
    (hqd : q.question.length = Dns.be16 (bytes.val.map (fun b : Std.U8 => UInt8.ofBitVec b.bv)) 4)
    (hov : Dns.StandardQuestionOverflow q)
    (hlist : server.Dns.listening self route = ok true)
    (hsize : server.Dns.server_size_ok octInst self route msg size = ok true)
    (hrep : server.Dns.reply_route self route = ok (some repRoute))
    (hholds : QueueProofs.Holds self.output outXs)
    (hroom : outXs.length < Q.val) :
    ∃ self', server.Dns.serve_query octInst self route msg size = ok self' ∧
      QueueProofs.Holds self'.output (outXs ++ [Queued.Respond repRoute (Origin.Query msg.octets 1#u16)]) ∧
      (1#u16).val = Dns.Rcode.formErr ∧
      (∀ r : Dns.Message, r.rcode = (1#u16).val → Dns.StandardQuestionError q r) := by
  obtain ⟨himm, herr⟩ := immediate_error_overflow_rfc octInst msg bytes q hoct hlen hop hqd hov
  obtain ⟨r, q', hpush, hcase⟩ := QueueProofs.push_spec self.output outXs hholds
    (Queued.Respond repRoute (Origin.Query msg.octets 1#u16))
  have hholds' : QueueProofs.Holds q' (outXs ++ [Queued.Respond repRoute (Origin.Query msg.octets 1#u16)]) := by
    rcases hcase with ⟨_, _, hh⟩ | ⟨hle, _, _⟩
    · exact hh
    · omega
  refine ⟨{ self with output := q' }, ?_, hholds', rfl, herr⟩
  unfold server.Dns.serve_query server.Dns.server_action server.Dns.write_action
    Dns.enqueue fictionet_core.queue.Queue.impl.len
  simp [lift, bind_ok, hlist, hsize, himm, hrep, hpush]

/-- Whether a route refers to TCP connection `key`. -/
def routeIsTcp (r : Route) (key : Std.U64) : Bool :=
  match r with
  | .Udp _ _ => false
  | .Tcp own => decide (own = key)

/-- Whether a queued output refers to TCP connection `key`. -/
def queuedUsesTcp {B : Type} (q : Queued B) (key : Std.U64) : Bool :=
  match q with
  | .Query r _ _ _ => routeIsTcp r key
  | .Respond r _ => routeIsTcp r key
  | _ => false

/-- Queued outputs referencing TCP connection `key`. -/
def queuedOnKey {B : Type} (outXs : List (Queued B)) (key : Std.U64) : List (Queued B) :=
  outXs.filter (fun q => queuedUsesTcp q key)

/-- Held server questions referencing TCP connection `key`. -/
def askedOnKey {B : Type} (askedXs : List (Asked B)) (key : Std.U64) : List (Asked B) :=
  askedXs.filter (fun a => routeIsTcp a.route key)

/-- Active pending lookups in `slots` (those indexed by `0 .. count - 1` with valid slot `< L`). -/
def activeLookups {S A L : Std.Usize} (lookups : slots.Slots (Pending S A) L) : List (Pending S A) :=
  (List.range lookups.count.val).filterMap fun i =>
    if hi : i < lookups.order.val.length then
      let slot := (lookups.order.val[i]'hi).val
      if hs : slot < lookups.rows.val.length then some (lookups.rows.val[slot]'hs) else none
    else none

/-- In-flight attempts across active lookups referencing TCP connection `key`. -/
def attemptsOnKey {S A L : Std.Usize} (lookups : slots.Slots (Pending S A) L) (key : Std.U64) :
    List Attempt :=
  (activeLookups lookups).flatMap fun p =>
    (p.attempts.val.take p.attempt_count.val).filter (fun a => routeIsTcp a.route key)

private theorem queue_any_loop_spec {T K : Type} {N : Std.Usize}
    (TestInst : table.Test K T) (test : K) (pred : T → Bool)
    (htest : ∀ x, TestInst.test test x = ok (pred x)) :
    ∀ (k : Nat) (left : Std.Usize) (q : fictionet_core.queue.Queue T N) (xs : List T) (found : Bool),
      left.val = k → k ≤ xs.length → QueueProofs.Holds q xs →
      ∃ q', table.queue_any_loop TestInst q test found left =
          ok (found || (xs.take k).any pred, q') ∧
        QueueProofs.Holds q' (xs.drop k ++ xs.take k) := by
  intro k
  induction k with
  | zero =>
    intro left q xs found hlv _ hh
    have hng : ¬ (left > 0#usize) := by scalar_tac
    refine ⟨q, by unfold table.queue_any_loop; simp [hng], by simpa using hh⟩
  | succ k ih =>
    intro left q xs found hlv hle hh
    cases xs with
    | nil => simp at hle
    | cons x rest =>
      have hpos : left > 0#usize := by scalar_tac
      obtain ⟨q1, hpop, hh1⟩ := QueueProofs.pop_spec q (x :: rest) hh
      obtain ⟨r, q2, hpush, hcase⟩ := QueueProofs.push_spec q1 rest hh1 x
      have hh2 : QueueProofs.Holds q2 (rest ++ [x]) := by
        rcases hcase with ⟨_, _, h⟩ | ⟨hfull, _, _⟩
        · exact h
        · have hcap := hh.2.1; simp at hcap hfull; omega
      obtain ⟨left1, hleft1, hleft1v⟩ := usize_sub_ok left 1#usize (by scalar_tac)
      obtain ⟨q', hloop, hh'⟩ := ih left1 q2 (rest ++ [x]) (found || pred x)
        (by simp at hleft1v; omega) (by simp at hle ⊢; omega) hh2
      refine ⟨q', ?_, ?_⟩
      · unfold table.queue_any_loop
        simp only [hpos, ↓reduceIte, hpop, List.head?_cons, bind_ok]
        change (do
          let (queue2, found1) ← (do
            let b ← TestInst.test test x
            let (_, queue3) ← fictionet_core.queue.Queue.push q1 x
            ok (queue3, found || b))
          let left1 ← left - 1#usize
          table.queue_any_loop TestInst queue2 test found1 left1) = _
        rw [htest x, bind_tc_ok, hpush, bind_tc_ok]
        change (do
          let __x ← ok (q2, found || pred x)
          match __x with
          | (queue2, found1) => do
            let left1 ← left - 1#usize
            table.queue_any_loop TestInst queue2 test found1 left1) = _
        rw [bind_tc_ok]
        change (do
          let left1 ← left - 1#usize
          table.queue_any_loop TestInst q2 test (found || pred x) left1) = _
        rw [hleft1, bind_tc_ok, hloop]
        congr 2
        have htake : (rest ++ [x]).take k = rest.take k := List.take_append_of_le_length (by simp at hle; omega)
        rw [htake, List.take_succ_cons, List.any_cons, Bool.or_assoc]
      · have hlenR : k ≤ rest.length := by simp at hle; omega
        have hdrop : (rest ++ [x]).drop k = rest.drop k ++ [x] := List.drop_append_of_le_length hlenR
        have htake : (rest ++ [x]).take k = rest.take k := List.take_append_of_le_length hlenR
        rw [hdrop, htake, List.append_assoc, List.singleton_append] at hh'
        simpa [List.drop_succ_cons, List.take_succ_cons] using hh'

private theorem table_queue_any_spec {T K : Type} {N : Std.Usize}
    (TestInst : table.Test K T) (test : K) (pred : T → Bool)
    (htest : ∀ x, TestInst.test test x = ok (pred x))
    (q : fictionet_core.queue.Queue T N) (xs : List T) (hh : QueueProofs.Holds q xs) :
    ∃ q', table.queue_any TestInst q test = ok (xs.any pred, q') ∧ QueueProofs.Holds q' xs := by
  unfold table.queue_any fictionet_core.queue.Queue.impl.len
  obtain ⟨q', hloop, hh'⟩ := queue_any_loop_spec TestInst test pred htest xs.length q.len q xs false
    hh.1 (le_refl _) hh
  refine ⟨q', by simp [hloop], ?_⟩
  simpa [List.drop_length, List.take_length] using hh'

private theorem table_any_onTcp_spec {A : Std.Usize} (p : Pending S A) (key : Std.U64)
    (hcnt : p.attempt_count.val ≤ A.val) :
    ∃ b, table.any table.OnTcp.Insts.Fictionet_engine_dnsTableTestAttempt p.attempts p.attempt_count key = ok b ∧
      (b = true ↔ (p.attempts.val.take p.attempt_count.val).any (fun a => routeIsTcp a.route key) = true) := by
  have hloop : ∀ (k : Nat) (at_ : Std.Usize), at_.val + k = p.attempt_count.val →
      ∃ b, table.any_loop table.OnTcp.Insts.Fictionet_engine_dnsTableTestAttempt
        p.attempts p.attempt_count key at_ = ok b ∧
        (b = true ↔ ∃ (i : Nat) (hi : i < A.val), at_.val ≤ i ∧ i < p.attempt_count.val ∧
          routeIsTcp (p.attempts.val[i]'(by rw [p.attempts.property]; exact hi)).route key = true) := by
    intro k
    induction k with
    | zero =>
      intro at_ hk
      have hge : ¬ (at_ < p.attempt_count) := by scalar_tac
      refine ⟨false, by unfold table.any_loop; simp [hge],
        ⟨fun h => (by cases h), fun ⟨i, _, h1, h2, _⟩ => by omega⟩⟩
    | succ k ih =>
      intro at_ hk
      have hlt : at_ < p.attempt_count := by scalar_tac
      have hltA : at_ < A := by scalar_tac
      have hltAv : at_.val < A.val := by scalar_tac
      have hidx : Array.index_usize p.attempts at_ =
          ok (p.attempts.val[at_.val]'(by rw [p.attempts.property]; exact hltAv)) := by
        simp [Array.index_usize, Slice.index_usize,
          List.getElem?_eq_getElem (by rw [p.attempts.property]; exact hltAv)]
      have htest : table.OnTcp.Insts.Fictionet_engine_dnsTableTestAttempt.test key
          (p.attempts.val[at_.val]'(by rw [p.attempts.property]; exact hltAv)) =
          ok (routeIsTcp (p.attempts.val[at_.val]'(by rw [p.attempts.property]; exact hltAv)).route key) := by
        unfold table.OnTcp.Insts.Fictionet_engine_dnsTableTestAttempt.test Route.is_tcp routeIsTcp
        cases (p.attempts.val[at_.val]'(by rw [p.attempts.property]; exact hltAv)).route <;> rfl
      cases hrt : routeIsTcp (p.attempts.val[at_.val]'(by rw [p.attempts.property]; exact hltAv)).route key with
      | true =>
        refine ⟨true, by unfold table.any_loop; simp [hlt, hltA, hidx, htest, hrt],
          ⟨fun _ => ⟨at_.val, hltAv, le_refl _, by omega, hrt⟩, fun _ => rfl⟩⟩
      | false =>
        obtain ⟨at1, hat1, hat1v⟩ := usize_add_ok at_ 1#usize (by scalar_tac)
        obtain ⟨b, hb, hiff⟩ := ih at1 (by simp at hat1v; omega)
        refine ⟨b, by unfold table.any_loop; simp [hlt, hltA, hidx, htest, hrt, hat1, hb], ?_⟩
        rw [hiff]
        constructor
        · rintro ⟨i, hi, h1, h2, hr⟩; exact ⟨i, hi, by simp at hat1v; omega, h2, hr⟩
        · rintro ⟨i, hi, h1, h2, hr⟩
          by_cases hia : i = at_.val
          · subst hia; rw [hrt] at hr; cases hr
          · exact ⟨i, hi, by simp at hat1v; omega, h2, hr⟩
  obtain ⟨b, hb, hiff⟩ := hloop p.attempt_count.val 0#usize (by simp)
  refine ⟨b, by unfold table.any; exact hb, ?_⟩
  rw [hiff, List.any_eq_true]
  constructor
  · rintro ⟨i, hiA, _, hic, hr⟩
    refine ⟨p.attempts.val[i]'(by rw [p.attempts.property]; exact hiA), ?_, hr⟩
    rw [List.mem_iff_getElem]
    exact ⟨i, by simp [List.length_take, p.attempts.property]; omega, by simp [List.getElem_take]⟩
  · rintro ⟨a, ha, hr⟩
    rw [List.mem_iff_getElem] at ha
    obtain ⟨i, hi, hget⟩ := ha
    simp only [List.length_take, p.attempts.property] at hi
    have hiA : i < A.val := by omega
    simp only [List.getElem_take] at hget
    exact ⟨i, hiA, Nat.zero_le _, by omega, by rwa [hget]⟩

private theorem slots_any_onTcp_false {S A L : Std.Usize}
    (lookups : slots.Slots (Pending S A) L) (key : Std.U64)
    (hlcnt : lookups.count.val ≤ L.val)
    (hacnt : ∀ p ∈ activeLookups lookups, p.attempt_count.val ≤ A.val)
    (hfalse : slots.Slots.any (Pending.Insts.CoreMarkerCopy S A)
      (table.OnTcp.Insts.Fictionet_engine_dnsTableTestPending S A) lookups key = ok false) :
    attemptsOnKey lookups key = [] := by
  have hloop : ∀ (k : Nat) (at_ : Std.Usize), at_.val + k = lookups.count.val →
      slots.Slots.find_from_loop (table.OnTcp.Insts.Fictionet_engine_dnsTableTestPending S A)
        lookups key at_ = ok lookups.count →
      ∀ i, at_.val ≤ i → i < lookups.count.val →
        ∀ (hi : i < lookups.order.val.length) (hs : (lookups.order.val[i]'hi).val < lookups.rows.val.length),
          ((lookups.rows.val[(lookups.order.val[i]'hi).val]'hs).attempts.val.take
            (lookups.rows.val[(lookups.order.val[i]'hi).val]'hs).attempt_count.val).filter
              (fun a => routeIsTcp a.route key) = [] := by
    intro k
    induction k with
    | zero => intro at_ hk _ i h1 h2; omega
    | succ k ih =>
      intro at_ hk hfind i h1 h2 hi hs
      have hlt : at_ < lookups.count := by scalar_tac
      have hltL : at_ < L := by scalar_tac
      have hltLv : at_.val < L.val := by scalar_tac
      have hord : Array.index_usize lookups.order at_ =
          ok (lookups.order.val[at_.val]'(by rw [lookups.order.property]; exact hltLv)) := by
        simp [Array.index_usize, Slice.index_usize,
          List.getElem?_eq_getElem (by rw [lookups.order.property]; exact hltLv)]
      set slot : Std.Usize := UScalar.cast .Usize (lookups.order.val[at_.val]'(by rw [lookups.order.property]; exact hltLv))
      have hslotv : slot.val = (lookups.order.val[at_.val]'(by rw [lookups.order.property]; exact hltLv)).val := by scalar_tac
      obtain ⟨at1, hat1, hat1v⟩ := usize_add_ok at_ 1#usize (by scalar_tac)
      unfold slots.Slots.find_from_loop at hfind
      simp only [hlt, hltL, ↓reduceIte, hord, lift, bind_ok] at hfind
      by_cases hslt : slot < L
      · have hsltv : slot.val < L.val := by scalar_tac
        have hrow : Array.index_usize lookups.rows slot =
            ok (lookups.rows.val[slot.val]'(by rw [lookups.rows.property]; exact hsltv)) := by
          simp [Array.index_usize, Slice.index_usize,
            List.getElem?_eq_getElem (by rw [lookups.rows.property]; exact hsltv)]
        set p := lookups.rows.val[slot.val]'(by rw [lookups.rows.property]; exact hsltv)
        have hp_mem : p ∈ activeLookups lookups := by
          unfold activeLookups
          rw [List.mem_filterMap]
          refine ⟨at_.val, List.mem_range.mpr (by omega), ?_⟩
          have hi' : at_.val < lookups.order.val.length := by rw [lookups.order.property]; exact hltLv
          have hs' : (lookups.order.val[at_.val]'hi').val < lookups.rows.val.length := by
            rw [lookups.rows.property, ← hslotv]; exact hsltv
          simp only [hi', hs', ↓reduceDIte]
          congr 1
          simp only [p, hslotv]
        obtain ⟨b, hb, hbiff⟩ := table_any_onTcp_spec p key (hacnt p hp_mem)
        have hslt' : UScalar.cast .Usize (lookups.order.val[at_.val]'(by rw [lookups.order.property]; exact hltLv)) < L := hslt
        have hrow' : Array.index_usize lookups.rows
            (UScalar.cast .Usize (lookups.order.val[at_.val]'(by rw [lookups.order.property]; exact hltLv))) = ok p := hrow
        simp only [hslt', ↓reduceIte, hrow', bind_ok,
          table.OnTcp.Insts.Fictionet_engine_dnsTableTestPending.test, hb] at hfind
        cases b with
        | true =>
          simp only [↓reduceIte, ok.injEq] at hfind
          have := congrArg UScalar.val hfind
          omega
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, hat1, bind_ok] at hfind
          by_cases hia : i = at_.val
          · subst hia
            rw [List.filter_eq_nil_iff]
            intro a ha hrt
            have hany : (p.attempts.val.take p.attempt_count.val).any (fun a => routeIsTcp a.route key) = true := by
              rw [List.any_eq_true]; exact ⟨a, by simpa [p, hslotv] using ha, hrt⟩
            have := hbiff.mpr hany
            cases this
          · exact ih at1 (by simp at hat1v; omega) hfind i (by simp at hat1v; omega) h2 hi hs
      · have hslt' : ¬ (UScalar.cast .Usize (lookups.order.val[at_.val]'(by rw [lookups.order.property]; exact hltLv)) < L) := hslt
        simp only [hslt', ↓reduceIte, hat1, bind_ok] at hfind
        by_cases hia : i = at_.val
        · subst hia
          have : slot.val < L.val := by rw [hslotv]; simpa [lookups.rows.property] using hs
          exact absurd (by scalar_tac : slot < L) hslt
        · exact ih at1 (by simp at hat1v; omega) hfind i (by simp at hat1v; omega) h2 hi hs
  unfold slots.Slots.any slots.Slots.find slots.Slots.find_from at hfalse
  obtain ⟨idx, hfind, hres⟩ := bind_eq_ok hfalse
  rw [ok.injEq] at hres
  have hge : lookups.count.val ≤ idx.val := by
    have : ¬ (idx < lookups.count) := by
      intro h; rw [decide_eq_true h] at hres; cases hres
    scalar_tac
  have hle : idx.val ≤ lookups.count.val := by
    have hbound : ∀ (k : Nat) (at_ : Std.Usize), at_.val + k = lookups.count.val →
        ∀ r, slots.Slots.find_from_loop (table.OnTcp.Insts.Fictionet_engine_dnsTableTestPending S A)
          lookups key at_ = ok r → r.val ≤ lookups.count.val := by
      intro k
      induction k with
      | zero =>
        intro at_ hk r hr
        unfold slots.Slots.find_from_loop at hr
        have hng : ¬ (at_ < lookups.count) := by scalar_tac
        simp [hng] at hr; subst hr; exact le_refl _
      | succ k ih =>
        intro at_ hk r hr
        unfold slots.Slots.find_from_loop at hr
        have hlt : at_ < lookups.count := by scalar_tac
        have hltL : at_ < L := by scalar_tac
        simp only [hlt, hltL, ↓reduceIte] at hr
        obtain ⟨_, _, hr⟩ := bind_eq_ok hr
        obtain ⟨slot, _, hr⟩ := bind_eq_ok hr
        by_cases hslt : slot < L
        · simp only [hslt, ↓reduceIte] at hr
          obtain ⟨_, _, hr⟩ := bind_eq_ok hr
          obtain ⟨b, _, hr⟩ := bind_eq_ok hr
          cases b with
          | true => simp at hr; subst hr; omega
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte] at hr
            obtain ⟨at1, hat1, hr⟩ := bind_eq_ok hr
            have hat1v : at1.val = at_.val + 1 := by
              obtain ⟨z, hz, hzv⟩ := usize_add_ok at_ 1#usize (by scalar_tac)
              rw [hz, ok.injEq] at hat1; subst hat1; simpa using hzv
            exact ih at1 (by omega) r hr
        · simp only [hslt, ↓reduceIte] at hr
          obtain ⟨at1, hat1, hr⟩ := bind_eq_ok hr
          have hat1v : at1.val = at_.val + 1 := by
            obtain ⟨z, hz, hzv⟩ := usize_add_ok at_ 1#usize (by scalar_tac)
            rw [hz, ok.injEq] at hat1; subst hat1; simpa using hzv
          exact ih at1 (by omega) r hr
    exact hbound lookups.count.val 0#usize (by simp) idx hfind
  have hidx_eq : idx = lookups.count := UScalar.eq_of_val_eq (by omega)
  rw [hidx_eq] at hfind
  have hnil := hloop lookups.count.val 0#usize (by simp) hfind
  unfold attemptsOnKey activeLookups
  rw [List.flatMap_eq_nil_iff]
  intro p hp
  rw [List.mem_filterMap] at hp
  obtain ⟨i, hi_rng, hsome⟩ := hp
  have hi_lt : i < lookups.count.val := List.mem_range.mp hi_rng
  split at hsome
  · rename_i hi_ord
    dsimp only at hsome
    split at hsome
    · rename_i hs_row
      simp at hsome; subst hsome
      exact hnil i (Nat.zero_le _) hi_lt hi_ord hs_row
    · cases hsome
  · cases hsome

/-- RFC 7766 3 and 6.2.3: `tick::Dns::close_if_idle` closes a TCP connection only
when `wake::Dns::outstanding` returns `false`, which guarantees that the engine's
actual output queue (`queuedOnKey`), held server questions (`askedOnKey`), and
in-flight lookup attempts (`attemptsOnKey`) on that connection are all empty —
satisfying `Dns.ClientSessionIdle` over the real engine state rather than empty
placeholders. -/
theorem close_if_idle_rfc {B : Type} {L S A C Q P X : Std.Usize}
    (self : Dns B L S A C Q P X) (at_ : Std.Usize) (closed : Bool)
    (self' : Dns B L S A C Q P X)
    (askedXs : List (Asked B)) (outXs : List (Queued B))
    (hAsked : QueueProofs.Holds self.asked askedXs)
    (hOut : QueueProofs.Holds self.output outXs)
    (hlcnt : self.lookups.count.val ≤ L.val)
    (hacnt : ∀ p ∈ (List.range self.lookups.count.val).filterMap (fun i =>
        if hi : i < self.lookups.order.val.length then
          let slot := (self.lookups.order.val[i]'hi).val
          if hs : slot < self.lookups.rows.val.length then some (self.lookups.rows.val[slot]'hs) else none
        else none), p.attempt_count.val ≤ A.val)
    (hclose : tick.Dns.close_if_idle self at_ = ok (closed, self'))
    (hcl : closed = true) :
    ∃ (hltC : at_.val < C.val) (self1 : Dns B L S A C Q P X),
      let key := (self.connections.val[at_.val]'(by rw [self.connections.property]; exact hltC)).key
      let qOnKey := outXs.filter fun q =>
        match q with
        | .Query (.Tcp k) _ _ _ => decide (k = key)
        | .Respond (.Tcp k) _ => decide (k = key)
        | _ => false
      let aOnKey := askedXs.filter fun a =>
        match a.route with | .Tcp k => decide (k = key) | .Udp _ _ => false
      let tOnKey := ((List.range self.lookups.count.val).filterMap fun i =>
        if hi : i < self.lookups.order.val.length then
          let slot := (self.lookups.order.val[i]'hi).val
          if hs : slot < self.lookups.rows.val.length then some (self.lookups.rows.val[slot]'hs) else none
        else none).flatMap fun p =>
          (p.attempts.val.take p.attempt_count.val).filter fun a =>
            match a.route with | .Tcp k => decide (k = key) | .Udp _ _ => false
      wake.Dns.outstanding self key = ok (false, self1) ∧
      qOnKey = [] ∧ aOnKey = [] ∧ tOnKey = [] ∧
      (∀ (msgOfQ : Queued B → Dns.Message) (msgOfA : Asked B → Dns.Message)
          (msgOfT : Attempt → Dns.Message),
        Dns.ClientSessionIdle
          (qOnKey.map msgOfQ)
          (aOnKey.map msgOfA ++ tOnKey.map msgOfT)) := by
  unfold tick.Dns.close_if_idle at hclose
  by_cases hge : at_ >= C
  · simp only [hge, ↓reduceIte, ok.injEq, Prod.mk.injEq] at hclose
    rw [← hclose.1] at hcl; cases hcl
  · have hltC : at_.val < C.val := by scalar_tac
    have hidx : Array.index_usize self.connections at_ =
        ok (self.connections.val[at_.val]'(by rw [self.connections.property]; exact hltC)) := by
      simp [Array.index_usize, Slice.index_usize,
        List.getElem?_eq_getElem (by rw [self.connections.property]; exact hltC)]
    simp only [hge, ↓reduceIte, hidx, bind_ok] at hclose
    obtain ⟨idle, hidle, hclose⟩ := bind_eq_ok hclose
    by_cases hgt : idle > self.now
    · simp only [hgt, ↓reduceIte, ok.injEq, Prod.mk.injEq] at hclose
      rw [← hclose.1] at hcl; cases hcl
    simp only [hgt, ↓reduceIte] at hclose
    obtain ⟨diff, hsub, hclose⟩ := bind_eq_ok hclose
    by_cases hact : (self.connections.val[at_.val]'(by rw [self.connections.property]; exact hltC)).activity > diff
    · simp only [hact, ↓reduceIte, ok.injEq, Prod.mk.injEq] at hclose
      rw [← hclose.1] at hcl; cases hcl
    simp only [hact, ↓reduceIte] at hclose
    obtain ⟨⟨b, self1⟩, hout, hclose⟩ := bind_eq_ok hclose
    cases b with
    | true =>
      simp at hclose
      rw [hclose.1] at hcl; cases hcl
    | false =>
      set key := (self.connections.val[at_.val]'(by rw [self.connections.property]; exact hltC)).key
      have hout' := hout
      unfold wake.Dns.outstanding at hout'
      obtain ⟨qA, hqA, -⟩ := table_queue_any_spec
        (table.Uses.Insts.Fictionet_engine_dnsTableTestAsked B) key
        (fun a : Asked B => routeIsTcp a.route key)
        (fun a => by
          unfold table.Uses.Insts.Fictionet_engine_dnsTableTestAsked
            table.Uses.Insts.Fictionet_engine_dnsTableTestAsked.test Route.is_tcp routeIsTcp
          cases ha : a.route <;> simp [ha])
        self.asked askedXs hAsked
      simp only [hqA, bind_ok, bind_tc_ok] at hout'
      have hAskedAny : askedXs.any (fun a => routeIsTcp a.route key) = false := by
        cases hba : askedXs.any (fun a => routeIsTcp a.route key)
        · rfl
        · simp [hba] at hout'
      simp only [hAskedAny, Bool.false_eq_true, ↓reduceIte] at hout'
      obtain ⟨bL, hbL, hout'⟩ := bind_eq_ok hout'
      have hLookupsFalse : bL = false := by
        cases bL
        · rfl
        · simp at hout'
      subst hLookupsFalse
      simp only [Bool.false_eq_true, ↓reduceIte] at hout'
      obtain ⟨qO, hqO, -⟩ := table_queue_any_spec
        (table.Uses.Insts.Fictionet_engine_dnsTableTestQueued B) key
        (fun q : Queued B => queuedUsesTcp q key)
        (fun q => by
          unfold table.Uses.Insts.Fictionet_engine_dnsTableTestQueued
            table.Uses.Insts.Fictionet_engine_dnsTableTestQueued.test Queued.uses Route.is_tcp
            queuedUsesTcp routeIsTcp
          cases q with
          | Query r _ _ _ => cases r <;> rfl
          | Respond r _ => cases r <;> rfl
          | _ => rfl)
        self.output outXs hOut
      obtain ⟨⟨b2, qO'⟩, hqO', hout'⟩ := bind_eq_ok hout'
      rw [hqO, ok.injEq, Prod.mk.injEq] at hqO'
      obtain ⟨rfl, rfl⟩ := hqO'
      change ok (outXs.any (fun q => queuedUsesTcp q key), _) = ok (false, self1) at hout'
      rw [ok.injEq, Prod.mk.injEq] at hout'
      have hOutAny : outXs.any (fun q => queuedUsesTcp q key) = false := hout'.1
      have hOutNil : queuedOnKey outXs key = [] := by
        unfold queuedOnKey
        rw [List.filter_eq_nil_iff]
        intro x hx hpred
        have : outXs.any (fun q => queuedUsesTcp q key) = true := List.any_eq_true.mpr ⟨x, hx, hpred⟩
        rw [hOutAny] at this; cases this
      have hAskedNil : askedOnKey askedXs key = [] := by
        unfold askedOnKey
        rw [List.filter_eq_nil_iff]
        intro x hx hpred
        have : askedXs.any (fun a => routeIsTcp a.route key) = true := List.any_eq_true.mpr ⟨x, hx, hpred⟩
        rw [hAskedAny] at this; cases this
      have hAttNil : attemptsOnKey self.lookups key = [] :=
        slots_any_onTcp_false self.lookups key hlcnt hacnt hbL
      have hOutNil' : (outXs.filter fun q =>
          match q with
          | .Query (.Tcp k) _ _ _ => decide (k = key)
          | .Respond (.Tcp k) _ => decide (k = key)
          | _ => false) = [] := by
        have heq : (fun q : Queued B =>
            match q with
            | .Query (.Tcp k) _ _ _ => decide (k = key)
            | .Respond (.Tcp k) _ => decide (k = key)
            | _ => false) = (fun q => queuedUsesTcp q key) := by
          funext q; cases q with
          | Query r _ _ _ => cases r <;> rfl
          | Respond r _ => cases r <;> rfl
          | _ => rfl
        rw [heq]; exact hOutNil
      have heqR : ∀ r : Route, (match r with | .Tcp k => decide (k = key) | .Udp _ _ => false) =
          routeIsTcp r key := fun r => by cases r <;> rfl
      have hAskedNil' : (askedXs.filter fun a =>
          match a.route with | .Tcp k => decide (k = key) | .Udp _ _ => false) = [] := by
        simpa [heqR, askedOnKey] using hAskedNil
      have hAttNil' : (((List.range self.lookups.count.val).filterMap fun i =>
          if hi : i < self.lookups.order.val.length then
            let slot := (self.lookups.order.val[i]'hi).val
            if hs : slot < self.lookups.rows.val.length then some (self.lookups.rows.val[slot]'hs) else none
          else none).flatMap fun p =>
            (p.attempts.val.take p.attempt_count.val).filter fun a =>
              match a.route with | .Tcp k => decide (k = key) | .Udp _ _ => false) = [] := by
        simpa [heqR, attemptsOnKey, activeLookups] using hAttNil
      refine ⟨hltC, self1, hout, hOutNil', hAskedNil', hAttNil', ?_⟩
      intro msgOfQ msgOfA msgOfT
      exact ⟨by rw [hOutNil']; rfl, by rw [hAskedNil', hAttNil']; rfl⟩

end DnsEngineServer
