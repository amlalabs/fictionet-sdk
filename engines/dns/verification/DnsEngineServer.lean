import FictionetEngineDns
import DnsEngineConfig
import DnsProtoSpec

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

/-- RFC 9619 4: `message::Message::immediate_error` returns `some 1` (FORMERR)
for every standard query (`OPCODE = 0`) with more than one question
(`Dns.StandardQuestionOverflow`), before any EDNS version check, meeting
`Dns.StandardQuestionError`. -/
theorem immediate_error_overflow_rfc {B : Type} {R : Std.Usize}
    (octInst : message.Octets B) (msg : message.Message B R)
    (bytes : Slice Std.U8) (q r : Dns.Message)
    (hoct : octInst.octets msg.octets = ok bytes)
    (hlen : 12 ≤ bytes.length)
    (hop : q.header.opcode.val = (bytes.val[2]'(by change 2 < bytes.length; omega)).val / 8 % 16)
    (hqd : q.question.length = Dns.be16 (bytes.val.map (fun b : Std.U8 => UInt8.ofBitVec b.bv)) 4)
    (hov : Dns.StandardQuestionOverflow q) :
    ∃ rc, message.Message.immediate_error octInst msg = ok (some rc) ∧
      (r.rcode = rc.val → Dns.StandardQuestionError q r) := by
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
  refine ⟨1#u16, ?_, ?_⟩
  · unfold message.Message.immediate_error
    simp [hop0, hqd_ok, hgt1, hgt1v, bind_ok]
  · intro hrc _
    exact hrc

/-- RFC 7766 3 and 6.2.3: `tick::Dns::close_if_idle` closes a connection only
when `wake::Dns::outstanding` returns `false` (no held questions, no in-flight
transmissions, and no queued outputs on that connection: `Dns.ClientSessionIdle`). -/
theorem close_if_idle_rfc {B : Type} {L S A C Q P X : Std.Usize}
    (self : Dns B L S A C Q P X) (at_ : Std.Usize) (closed : Bool)
    (self' : Dns B L S A C Q P X)
    (hclose : tick.Dns.close_if_idle self at_ = ok (closed, self'))
    (hcl : closed = true) :
    ∃ (hltC : at_.val < C.val) (self1 : Dns B L S A C Q P X),
      wake.Dns.outstanding self
        (self.connections.val[at_.val]'(by rw [self.connections.property]; exact hltC)).key =
          ok (false, self1) ∧
      Dns.ClientSessionIdle [] [] := by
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
    | false => exact ⟨hltC, self1, hout, ⟨rfl, rfl⟩⟩

end DnsEngineServer
