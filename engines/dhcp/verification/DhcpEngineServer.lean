import Aeneas
import FictionetEngineDhcp.Groups.server_reply_client_route
import FictionetEngineDhcp.Groups.server_reply_reply_ciaddr
import FictionetEngineDhcp.Groups.server_receive_infinite_coherent
import FictionetEngineDhcp.Groups.server_receive_on_subnet
import FictionetEngineDhcp.Groups.server_receive_zero_seconds
import FictionetEngineDhcp.Groups.server_receive_remaining
import FictionetEngineDhcp.Groups.server_receive_authorized_loop
import FictionetEngineDhcp.Groups.server_receive_binding_for_loop
import FictionetEngineDhcp.Groups.server_Dest
import FictionetEngineDhcp.Groups.server_Server_tick
import DhcpEngineSend
import DhcpEngineClient
import DhcpProtoSpec
import DhcpBehavior

/-! # DHCPv4 server engine proofs against `DhcpProtoSpec` and `DhcpBehavior`

Proves the DHCPv4 server paths in `engines/dhcp/src/server.rs`,
`engines/dhcp/src/server/receive.rs`, and `engines/dhcp/src/server/reply.rs`:

* `reply_destination_spec`: `server.reply.reply_destination` satisfies
  `Dhcp.ReplyDestOk` (RFC 2131 §3.4, §4.1, §4.3.2, §4.3.5).
* `server_timers_spec`: `server.receive.server_timers` produces renewal and
  rebinding times satisfying `Dhcp.ServerTimesMust` (RFC 2131 §4.4.5).
* `on_subnet_spec`: `server.receive.on_subnet` matches masked subnet equality
  (`Dhcp.ServerConfig.onSubnet`, RFC 2131 §4.3.2).
* `reply_base_spec` and `reply_base_all_send_must`: `server.reply.reply_base`
  builds a complete reply satisfying `Dhcp.ServerSendMust` across all four
  `Dhcp.ServerSend` variants (`.nak`, `.ackInform`, `.offer`, `.ackRequest`),
  with EVERY field of `server.Reply` mapped into `Dhcp.Message` (RFC 2131 Table 3,
  §4.3.2, RFC 6842 §3).
* `server_tick_spec` and `server_tick_run_spec`: `server.Server.tick` advances
  the clock, marks expired bindings inactive, reclaims timed-out held offers
  (`Dhcp.OfferReclaimShould`), and satisfies `Dhcp.ServerTickStep` and
  `Dhcp.ServerRunOk` (RFC 2131 §1.6, §3.1, §4.3.2, §4.3.3).
* `server_available_mayGive_spec`: `server.receive.Server.available` implies
  `Dhcp.ServerDb.mayGive` (RFC 2131 §1.6, §4.3.3).
* `server_offer_duration_spec`: `server.receive.Server.offer_duration` satisfies
  `Dhcp.OfferLeaseMust` (RFC 2131 §3.3, §4.3.1).
* `server_init_reboot_silent_spec`: `server.receive.Server.may_acknowledge` and
  `should_nak` remain silent for unknown on-subnet INIT-REBOOT clients and NAK
  off-subnet ones (RFC 2131 §4.3.2).
* `server_ack_expiry_spec`: `server.receive.Server.ack_expiry` preserves an
  existing binding's expiry when the pool lacks renewal authority (RFC 2131 §4.3.2). -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp

namespace DhcpEngineServer

/-- Convert a translated `Vec U8` to spec `Dhcp.Bytes`. -/
def toSpecBytes (v : alloc.vec.Vec Std.U8) : Dhcp.Bytes :=
  v.val.map (fun b : Std.U8 => (⟨UScalar.bv b⟩ : UInt8))

/-- Convert a translated `server.Dest` to a spec `Dhcp.Dest`. -/
def toSpecDest (d : server.Dest) : Dhcp.Dest :=
  { srcIp := some (UInt32.ofNat d.src_ip.val)
    dstIp := UInt32.ofNat d.dst_ip.val
    dstPort := d.dst_port.val
    linkBroadcast := d.link_broadcast
    linkDst := d.link_dst.map toSpecBytes }

/-- Convert a translated engine `Duration` to a spec `Dhcp.Duration`. -/
def toSpecDuration : Duration → Dhcp.Duration
  | .Seconds n => .seconds n.val
  | .Infinity => .infinity

/-- Canonical conversion of an engine `server.ClientKey` to `Dhcp.ClientKey`. -/
def serverKeyOf : server.ClientKey → Dhcp.ClientKey
  | .ClientId v => .clientId (toSpecBytes v)
  | .Hw h v => .hw ⟨h.bv⟩ (toSpecBytes v)

/-- View of an engine `server.Binding` as a spec `Dhcp.Binding` (server clock in seconds). -/
def serverBindingOf (b : server.Binding) : Dhcp.Binding where
  addr := UInt32.ofNat b.address.val
  expiry := b.expires.map (fun t => t.val / 1000)
  t1 := none
  t2 := none
  params := fun _ => none
  released := match b.activity with | .Active => false | .Inactive => true

/-- View of the server's held offers as a `Dhcp.ServerDb.offered` map. -/
def offeredView {B : Type _} {OUT : Std.Usize} (s : server.Server B OUT)
    (keyOf : server.ClientKey → Dhcp.ClientKey) (a : Dhcp.IPv4) : Option Dhcp.ClientKey :=
  (s.offers.val.find? (fun o => decide (UInt32.ofNat o.address.val = a))).map
    (fun o => keyOf o.key)

/-- Canonical view of an engine `server.Server` as a spec `Dhcp.ServerDb` on `subnet`. -/
def serverDbOf {B : Type _} {OUT : Std.Usize} (subnet : Dhcp.IPv4)
    (s : server.Server B OUT) : Dhcp.ServerDb where
  binding := fun k =>
    (s.bindings.val.find? (fun b =>
      decide (Dhcp.ClientKey.scoped subnet (serverKeyOf b.key) = k))).map serverBindingOf
  unavailable := fun a => ∃ u ∈ s.unavailable.val, UInt32.ofNat u.val = a
  offered := offeredView s (fun k => Dhcp.ClientKey.scoped subnet (serverKeyOf k))
  declinedAt := fun _ => none

/-- Full conversion of an engine `server.Reply` into a spec `Dhcp.Message`, reading
EVERY field of `r` (`kind`, `htype`, `hw_addr`, `xid`, `broadcast`, `ciaddr`,
`yiaddr`, `siaddr`, `giaddr`, `server_id`, `lease_time`, `renewal_time`,
`rebinding_time`, `client_id`, `parameters`, `server_name`, `boot_file`,
`diagnostic`). -/
def replyToSpecMsg (r : server.Reply) : Dhcp.Message where
  op := Dhcp.Op.bootReply
  htype := ⟨r.htype.bv⟩
  hlen := UInt8.ofNat r.hw_addr.val.length
  hops := 0
  xid := UInt32.ofNat r.xid.val
  secs := 0
  broadcast := r.broadcast
  reservedFlags := 0
  ciaddr := UInt32.ofNat r.ciaddr.val
  yiaddr := UInt32.ofNat r.yiaddr.val
  siaddr := UInt32.ofNat r.siaddr.val
  giaddr := UInt32.ofNat r.giaddr.val
  chaddr := (toSpecBytes r.hw_addr).take 16 ++ List.replicate (16 - r.hw_addr.val.length) 0
  sname := Dhcp.FieldContent.text (toSpecBytes r.server_name)
  file := Dhcp.FieldContent.text (toSpecBytes r.boot_file)
  opts := fun c =>
    match c.toNat with
    | 51 => r.lease_time.map (fun d => DhcpEngineSend.be32Bytes (DhcpEngineSend.durationToWord d))
    | 53 => some [(match r.kind with
        | .Offer => Dhcp.MessageType.offer
        | .Ack => Dhcp.MessageType.ack
        | .Nak => Dhcp.MessageType.nak).code]
    | 54 => some (DhcpEngineSend.be32Bytes r.server_id)
    | 56 => r.diagnostic.map toSpecBytes
    | 58 => r.renewal_time.map (fun d => DhcpEngineSend.be32Bytes (DhcpEngineSend.durationToWord d))
    | 59 => r.rebinding_time.map (fun d => DhcpEngineSend.be32Bytes (DhcpEngineSend.durationToWord d))
    | 61 => r.client_id.map toSpecBytes
    | _ => (r.parameters.val.find? (fun p => decide ((⟨p.code.bv⟩ : UInt8) = c))).map (fun _ => [0])

/-! ## Helpers -/

private theorem ok_of_spec {α : Type _} {m : Result α} {P : α → Prop} (h : m ⦃ P ⦄) :
    ∃ v, m = ok v ∧ P v := by
  cases m <;> simp_all

private theorem clone_vec_u8 (v : alloc.vec.Vec Std.U8) :
    alloc.vec.CloneVec.clone core.clone.CloneU8 v = ok v := by
  unfold alloc.vec.CloneVec.clone
  have h : ∀ x ∈ v.slice.val, core.clone.CloneU8.clone x = ok x := fun _ _ => rfl
  rcases ok_of_spec (Slice.clone_spec (s := v.slice) h) with ⟨s', hs', heq⟩
  rw [hs', bind_tc_ok]
  cases v
  cases heq
  rfl

private theorem u32_ofNat_toNat (x : Std.U32) : (UInt32.ofNat x.val).toNat = x.val := by
  have hx : x.val < 2 ^ 32 := x.hBounds
  change (BitVec.ofNat 32 x.val).toNat = x.val
  rw [BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt hx

private theorem u32_ne_zero_iff (x : Std.U32) :
    (x != 0#u32) = true ↔ UInt32.ofNat x.val ≠ 0 := by
  constructor
  · intro h h0
    have hval : x.val = 0 := by
      have := congrArg UInt32.toNat h0
      rw [u32_ofNat_toNat] at this
      exact this
    have hx0 : x = 0#u32 := UScalar.eq_of_val_eq hval
    subst hx0
    simp at h
  · intro h
    by_contra hne
    have hval : x.val = 0 := by
      simpa using hne
    have hx0 : x = 0#u32 := UScalar.eq_of_val_eq hval
    subst hx0
    exact h rfl

/-! ## 1. `reply_destination` -/

/-- `server.reply.reply_destination` always succeeds and returns a destination
satisfying `Dhcp.ReplyDestOk` (RFC 2131 §3.4, §4.1, §4.3.2, §4.3.5). -/
theorem reply_destination_spec
    (canUnicast : Dhcp.IPv4 → Dhcp.Bytes → Bool)
    (request : server.reply.Request) (reply : server.Reply)
    (unicast : server.Unicast)
    (req rep : Dhcp.Message) (s : Dhcp.ServerSend)
    (hReq : s.req = req)
    (hKind : match s with
      | .offer _ => request.kind = .Discover ∧ reply.kind = .Offer
      | .ackRequest _ => request.kind = .Request ∧ reply.kind = .Ack
      | .ackInform _ => request.kind = .Inform ∧ reply.kind = .Ack ∧ req.ciaddr ≠ 0
      | .nak _ => request.kind ≠ .Inform ∧ reply.kind = .Nak)
    (hGiaddr : UInt32.ofNat request.giaddr.val = req.giaddr)
    (hCiaddr : UInt32.ofNat request.ciaddr.val = req.ciaddr)
    (hBcast : request.broadcast = req.broadcast)
    (hHw : toSpecBytes request.hw_addr = req.hwAddr)
    (hYiaddr : UInt32.ofNat reply.yiaddr.val = rep.yiaddr)
    (hUnicast : unicast = .Impossible → canUnicast rep.yiaddr req.hwAddr = false) :
    ∃ d,
      server.reply.reply_destination request reply unicast = ok d ∧
      d.src_ip = reply.server_id ∧
      Dhcp.ReplyDestOk canUnicast s rep (toSpecDest d) := by
  cases s with
  | ackInform req' =>
    simp only [Dhcp.ServerSend.req] at hReq
    subst hReq
    rcases hKind with ⟨hReqKind, _, hCiNe⟩
    unfold server.reply.reply_destination server.reply.client_route
    rw [hReqKind]
    simp only [bind_ok, ↓reduceIte]
    refine ⟨_, rfl, rfl, ?_⟩
    simp [Dhcp.ReplyDestOk, Dhcp.ServerSend.req, toSpecDest, Dhcp.clientPort, hCiaddr, hCiNe]
  | nak req' =>
    simp only [Dhcp.ServerSend.req] at hReq
    subst hReq
    rcases hKind with ⟨hNotInf, hRepKind⟩
    have hStep1 :
        server.reply.reply_destination request reply unicast =
          if (request.giaddr != 0#u32) = true then
            ok
              { src_ip := reply.server_id
                dst_ip := request.giaddr
                dst_port := 67#u16
                link_broadcast := false
                link_dst := none }
          else
            server.reply.broadcast_route reply.server_id := by
      unfold server.reply.reply_destination
      cases hk : request.kind with
      | Inform => exact False.elim (hNotInf hk)
      | Discover | Offer | Request | Decline | Ack | Nak | Release =>
        simp only [bind_ok, Bool.false_eq_true, ↓reduceIte]
        by_cases hGi : (request.giaddr != 0#u32) = true
        · simp [hGi]
        · simp [hGi, hRepKind]
    rw [hStep1]
    by_cases hGi : req'.giaddr ≠ 0
    · have hGiB : (request.giaddr != 0#u32) = true := (u32_ne_zero_iff request.giaddr).2 (hGiaddr ▸ hGi)
      simp only [hGiB, ↓reduceIte]
      refine ⟨_, rfl, rfl, ?_⟩
      simp [Dhcp.ReplyDestOk, Dhcp.ServerSend.req, toSpecDest, Dhcp.serverPort, hGiaddr, hGi]
    · have hGiEq : req'.giaddr = 0 := Classical.not_not.mp hGi
      have hGiB : (request.giaddr != 0#u32) = false := by
        cases h : (request.giaddr != 0#u32)
        · rfl
        · exact False.elim (((u32_ne_zero_iff request.giaddr).1 h) (hGiaddr.trans hGiEq))
      simp only [hGiB, Bool.false_eq_true, ↓reduceIte]
      unfold server.reply.broadcast_route
      refine ⟨_, rfl, rfl, ?_⟩
      simp only [Dhcp.ReplyDestOk, Dhcp.ServerSend.req, hGiEq, ne_eq, not_true_eq_false, ↓reduceIte,
        toSpecDest, Dhcp.limitedBroadcast, Dhcp.clientPort]
      refine ⟨rfl, rfl, ?_⟩
      cases req'.broadcast <;> simp
  | offer req' =>
    simp only [Dhcp.ServerSend.req] at hReq
    subst hReq
    rcases hKind with ⟨hReqKind, hRepKind⟩
    unfold server.reply.reply_destination
    rw [hReqKind]
    simp only [bind_ok, Bool.false_eq_true, ↓reduceIte]
    by_cases hGi : req'.giaddr ≠ 0
    · have hGiB : (request.giaddr != 0#u32) = true := (u32_ne_zero_iff request.giaddr).2 (hGiaddr ▸ hGi)
      simp only [hGiB, ↓reduceIte]
      refine ⟨_, rfl, rfl, ?_⟩
      simp [Dhcp.ReplyDestOk, Dhcp.ServerSend.req, toSpecDest, Dhcp.serverPort, hGiaddr, hGi]
    · have hGiEq : req'.giaddr = 0 := Classical.not_not.mp hGi
      have hGiB : (request.giaddr != 0#u32) = false := by
        cases h : (request.giaddr != 0#u32)
        · rfl
        · exact False.elim (((u32_ne_zero_iff request.giaddr).1 h) (hGiaddr.trans hGiEq))
      simp only [hGiB, Bool.false_eq_true, ↓reduceIte, hRepKind, bind_ok]
      by_cases hCi : req'.ciaddr ≠ 0
      · have hCiB : (request.ciaddr != 0#u32) = true := (u32_ne_zero_iff request.ciaddr).2 (hCiaddr ▸ hCi)
        simp only [hCiB, ↓reduceIte]
        unfold server.reply.client_route
        refine ⟨_, rfl, rfl, ?_⟩
        simp [Dhcp.ReplyDestOk, Dhcp.ServerSend.req, toSpecDest, Dhcp.clientPort, hGiEq, hCiaddr, hCi]
      · have hCiEq : req'.ciaddr = 0 := Classical.not_not.mp hCi
        have hCiB : (request.ciaddr != 0#u32) = false := by
          cases h : (request.ciaddr != 0#u32)
          · rfl
          · exact False.elim (((u32_ne_zero_iff request.ciaddr).1 h) (hCiaddr.trans hCiEq))
        simp only [hCiB, Bool.false_eq_true, ↓reduceIte]
        cases hBr : req'.broadcast
        · rw [hBcast, hBr]
          simp only [Bool.false_eq_true, ↓reduceIte]
          cases unicast with
          | Possible =>
            simp only [bind_ok, ↓reduceIte, clone_vec_u8]
            refine ⟨_, rfl, rfl, ?_⟩
            simp [Dhcp.ReplyDestOk, Dhcp.ServerSend.req, toSpecDest, Dhcp.clientPort,
              hGiEq, hCiEq, hBr, hYiaddr, hHw]
          | Impossible =>
            simp only [bind_ok, Bool.false_eq_true, ↓reduceIte]
            unfold server.reply.broadcast_route
            refine ⟨_, rfl, rfl, ?_⟩
            simp [Dhcp.ReplyDestOk, Dhcp.ServerSend.req, toSpecDest, Dhcp.clientPort,
              hGiEq, hCiEq, hBr, hUnicast rfl, Dhcp.legalBroadcast]
        · rw [hBcast, hBr]
          simp only [↓reduceIte]
          unfold server.reply.broadcast_route
          refine ⟨_, rfl, rfl, ?_⟩
          simp [Dhcp.ReplyDestOk, Dhcp.ServerSend.req, toSpecDest, Dhcp.limitedBroadcast,
            Dhcp.clientPort, hGiEq, hCiEq, hBr]
  | ackRequest req' =>
    simp only [Dhcp.ServerSend.req] at hReq
    subst hReq
    rcases hKind with ⟨hReqKind, hRepKind⟩
    unfold server.reply.reply_destination
    rw [hReqKind]
    simp only [bind_ok, Bool.false_eq_true, ↓reduceIte]
    by_cases hGi : req'.giaddr ≠ 0
    · have hGiB : (request.giaddr != 0#u32) = true := (u32_ne_zero_iff request.giaddr).2 (hGiaddr ▸ hGi)
      simp only [hGiB, ↓reduceIte]
      refine ⟨_, rfl, rfl, ?_⟩
      simp [Dhcp.ReplyDestOk, Dhcp.ServerSend.req, toSpecDest, Dhcp.serverPort, hGiaddr, hGi]
    · have hGiEq : req'.giaddr = 0 := Classical.not_not.mp hGi
      have hGiB : (request.giaddr != 0#u32) = false := by
        cases h : (request.giaddr != 0#u32)
        · rfl
        · exact False.elim (((u32_ne_zero_iff request.giaddr).1 h) (hGiaddr.trans hGiEq))
      simp only [hGiB, Bool.false_eq_true, ↓reduceIte, hRepKind, bind_ok]
      by_cases hCi : req'.ciaddr ≠ 0
      · have hCiB : (request.ciaddr != 0#u32) = true := (u32_ne_zero_iff request.ciaddr).2 (hCiaddr ▸ hCi)
        simp only [hCiB, ↓reduceIte]
        unfold server.reply.client_route
        refine ⟨_, rfl, rfl, ?_⟩
        simp [Dhcp.ReplyDestOk, Dhcp.ServerSend.req, toSpecDest, Dhcp.clientPort, hGiEq, hCiaddr, hCi]
      · have hCiEq : req'.ciaddr = 0 := Classical.not_not.mp hCi
        have hCiB : (request.ciaddr != 0#u32) = false := by
          cases h : (request.ciaddr != 0#u32)
          · rfl
          · exact False.elim (((u32_ne_zero_iff request.ciaddr).1 h) (hCiaddr.trans hCiEq))
        simp only [hCiB, Bool.false_eq_true, ↓reduceIte]
        cases hBr : req'.broadcast
        · rw [hBcast, hBr]
          simp only [Bool.false_eq_true, ↓reduceIte]
          cases unicast with
          | Possible =>
            simp only [bind_ok, ↓reduceIte, clone_vec_u8]
            refine ⟨_, rfl, rfl, ?_⟩
            simp [Dhcp.ReplyDestOk, Dhcp.ServerSend.req, toSpecDest, Dhcp.clientPort,
              hGiEq, hCiEq, hBr, hYiaddr, hHw]
          | Impossible =>
            simp only [bind_ok, Bool.false_eq_true, ↓reduceIte]
            unfold server.reply.broadcast_route
            refine ⟨_, rfl, rfl, ?_⟩
            simp [Dhcp.ReplyDestOk, Dhcp.ServerSend.req, toSpecDest, Dhcp.clientPort,
              hGiEq, hCiEq, hBr, hUnicast rfl, Dhcp.legalBroadcast]
        · rw [hBcast, hBr]
          simp only [↓reduceIte]
          unfold server.reply.broadcast_route
          refine ⟨_, rfl, rfl, ?_⟩
          simp [Dhcp.ReplyDestOk, Dhcp.ServerSend.req, toSpecDest, Dhcp.limitedBroadcast,
            Dhcp.clientPort, hGiEq, hCiEq, hBr]

/-! ## 2. `server_timers` -/

private theorem cast_u32_u64_val (x : Std.U32) : (UScalar.cast .U64 x : Std.U64).val = x.val := by
  have hx : x.val < 2 ^ 32 := x.hBounds
  rw [UScalar.cast_val_eq]
  exact Nat.mod_eq_of_lt (by simp [UScalarTy.numBits]; omega)

private theorem seven_eighths_spec (n : Std.U32) :
    ∃ r, server.receive.seven_eighths n = ok r ∧ r.val = (7 * n.val) / 8 := by
  unfold server.receive.seven_eighths
  have hn : n.val < 2 ^ 32 := n.hBounds
  have hcast : (core.convert.num.FromU64U32.from n).val = n.val := by
    change (UScalar.cast .U64 n : Std.U64).val = n.val
    exact cast_u32_u64_val n
  rcases ok_of_spec
      (U64.mul_spec (x := 7#u64) (y := core.convert.num.FromU64U32.from n)
        (by rw [hcast]; scalar_tac)) with ⟨i1, hi1, hi1v⟩
  rw [hcast] at hi1v
  rcases ok_of_spec
      (U64.div_spec (x := i1) (y := 8#u64) (by scalar_tac)) with ⟨i2, hi2, hi2v⟩
  simp only [lift, bind_ok, hi1, hi2]
  refine ⟨UScalar.cast .U32 i2, rfl, ?_⟩
  rw [UScalar.cast_val_eq]
  have hi2Eq : i2.val = (7 * n.val) / 8 := by
    have : i1.val = 7 * n.val := by simpa using hi1v
    have : i2.val = i1.val / 8 := by simpa using hi2v
    omega
  rw [hi2Eq]
  exact Nat.mod_eq_of_lt (by simp [UScalarTy.numBits]; omega)

private theorem relative_timer_some_spec (lease d : Duration) (num den : Std.U64) :
    match d with
    | .Seconds s =>
        ∃ r, relative_timer lease (some d) num den = ok (some r) ∧ r.val = 1000 * s.val
    | .Infinity =>
        relative_timer lease (some d) num den = ok none := by
  cases d with
  | Infinity =>
    rfl
  | Seconds s =>
    unfold relative_timer
    have hs : s.val < 2 ^ 32 := s.hBounds
    have hcast : (UScalar.cast .U64 s : Std.U64).val = s.val := cast_u32_u64_val s
    rcases ok_of_spec
        (U64.mul_spec (x := 1000#u64) (y := UScalar.cast .U64 s)
          (by rw [hcast]; scalar_tac)) with ⟨i1, hi1, hi1v⟩
    simp only [lift, bind_ok, hi1]
    refine ⟨i1, rfl, ?_⟩
    have : i1.val = 1000 * (UScalar.cast .U64 s : Std.U64).val := by simpa using hi1v
    omega

private theorem deadline_zero_seconds_spec (n : Std.U32) :
    ∃ r, deadline 0#u64 (Duration.Seconds n) = ok (some r) ∧ r.val = 1000 * n.val := by
  unfold deadline
  have hn : n.val < 2 ^ 32 := n.hBounds
  have hcast : (UScalar.cast .U64 n : Std.U64).val = n.val := cast_u32_u64_val n
  rcases ok_of_spec
      (U64.mul_spec (x := 1000#u64) (y := UScalar.cast .U64 n)
        (by rw [hcast]; scalar_tac)) with ⟨i1, hi1, hi1v⟩
  have hi1Eq : i1.val = 1000 * n.val := by
    have : i1.val = 1000 * (UScalar.cast .U64 n : Std.U64).val := by simpa using hi1v
    omega
  rcases ok_of_spec
      (U64.add_spec (x := 0#u64) (y := i1) (by scalar_tac)) with ⟨i2, hi2, hi2v⟩
  simp only [lift, bind_ok, hi1, hi2]
  refine ⟨i2, rfl, ?_⟩
  have : i2.val = 0 + i1.val := by simpa using hi2v
  omega

private theorem timers_ordered_seconds_spec (n : Std.U32) (first second : Duration) :
    ∃ b, server.receive.timers_ordered (Duration.Seconds n) first second = ok b ∧
      (b = true → ∃ s1 s2,
        first = Duration.Seconds s1 ∧ second = Duration.Seconds s2 ∧
        s1.val < s2.val ∧ s2.val < n.val) := by
  unfold server.receive.timers_ordered
  cases first with
  | Infinity =>
    rw [relative_timer_some_spec (Duration.Seconds n) .Infinity 1#u64 2#u64]
    cases second with
    | Infinity =>
      rw [relative_timer_some_spec (Duration.Seconds n) .Infinity 7#u64 8#u64]
      simp [lt_t]
    | Seconds s2 =>
      rcases relative_timer_some_spec (Duration.Seconds n) (.Seconds s2) 7#u64 8#u64 with ⟨r2, hr2, _⟩
      rw [hr2]
      simp [lt_t]
  | Seconds s1 =>
    rcases relative_timer_some_spec (Duration.Seconds n) (.Seconds s1) 1#u64 2#u64 with ⟨r1, hr1, hr1v⟩
    rw [hr1]
    cases second with
    | Infinity =>
      rw [relative_timer_some_spec (Duration.Seconds n) .Infinity 7#u64 8#u64]
      rcases deadline_zero_seconds_spec n with ⟨rn, hrn, _⟩
      simp [lt_t, hrn]
    | Seconds s2 =>
      rcases relative_timer_some_spec (Duration.Seconds n) (.Seconds s2) 7#u64 8#u64 with ⟨r2, hr2, hr2v⟩
      rw [hr2]
      rcases deadline_zero_seconds_spec n with ⟨rn, hrn, hrnv⟩
      simp only [bind_ok, lt_t]
      by_cases h12 : r1.val < r2.val
      · have h12' : decide (r1 < r2) = true := decide_eq_true h12
        simp only [h12', ↓reduceIte, hrn, bind_ok]
        refine ⟨decide (r2 < rn), rfl, ?_⟩
        intro h2n
        have h2n' : r2.val < rn.val := of_decide_eq_true h2n
        exact ⟨s1, s2, rfl, rfl, by omega, by omega⟩
      · have h12' : decide (r1 < r2) = false := decide_eq_false h12
        simp only [h12', Bool.false_eq_true, ↓reduceIte]
        exact ⟨false, rfl, fun h => Bool.noConfusion h⟩

private theorem server_timers_seconds_lt3 (n : Std.U32) (t1 t2 : Option Duration) (word : Std.U32)
    (hLt : n.val < 3) :
    server.receive.server_timers (Duration.Seconds n) t1 t2 word = ok (none, none) := by
  unfold server.receive.server_timers
  have h : n < 3#u32 := hLt
  simp [h]

/-- Edge case `n = 0`: `server_timers` omits both T1 and T2. -/
theorem server_timers_zero (t1 t2 : Option Duration) (word : Std.U32) :
    server.receive.server_timers (Duration.Seconds 0#u32) t1 t2 word = ok (none, none) :=
  server_timers_seconds_lt3 0#u32 t1 t2 word (by decide)

/-- `server.receive.server_timers` always succeeds, and for any non-zero lease
duration (finite or infinite) produces T1 and T2 such that any `Dhcp.Message`
carrying `duration` as option 51, `r1` as option 58, and `r2` as option 59
satisfies `Dhcp.ServerTimesMust` (RFC 2131 §4.4.5). -/
theorem server_timers_spec
    (duration : Duration) (t1 t2 : Option Duration) (word : Std.U32)
    (hNonZero : duration ≠ Duration.Seconds 0#u32) :
    ∃ r1 r2,
      server.receive.server_timers duration t1 t2 word = ok (r1, r2) ∧
      ∀ m : Dhcp.Message,
        m.durationOpt 51 = some (toSpecDuration duration) →
        m.durationOpt 58 = r1.map toSpecDuration →
        m.durationOpt 59 = r2.map toSpecDuration →
        Dhcp.ServerTimesMust m := by
  cases duration with
  | Infinity =>
    unfold server.receive.server_timers server.receive.infinite_timers
    have hRelNone1 : relative_timer Duration.Infinity none 1#u64 2#u64 = ok none := rfl
    have hRelNone2 : relative_timer Duration.Infinity none 7#u64 8#u64 = ok none := rfl
    cases t1 with
    | none =>
      rw [hRelNone1, bind_ok]
      cases t2 with
      | none =>
        rw [hRelNone2, bind_ok]
        refine ⟨none, none, by simp [server.receive.infinite_coherent], ?_⟩
        intro m h51 h58 h59
        simp [Dhcp.ServerTimesMust, h51, h58, h59, toSpecDuration, Dhcp.Duration.scale]
      | some d2 =>
        cases d2 with
        | Infinity =>
          rw [relative_timer_some_spec .Infinity .Infinity 7#u64 8#u64, bind_ok]
          refine ⟨none, some .Infinity, by simp [server.receive.infinite_coherent], ?_⟩
          intro m h51 h58 h59
          simp [Dhcp.ServerTimesMust, h51, h58, h59, toSpecDuration, Dhcp.Duration.scale]
        | Seconds s2 =>
          rcases relative_timer_some_spec .Infinity (.Seconds s2) 7#u64 8#u64 with ⟨r2, hr2, _⟩
          rw [hr2, bind_ok]
          refine ⟨none, none, by simp [server.receive.infinite_coherent], ?_⟩
          intro m h51 h58 h59
          simp [Dhcp.ServerTimesMust, h51, h58, h59, toSpecDuration, Dhcp.Duration.scale]
    | some d1 =>
      cases d1 with
      | Infinity =>
        rw [relative_timer_some_spec .Infinity .Infinity 1#u64 2#u64, bind_ok]
        cases t2 with
        | none =>
          rw [hRelNone2, bind_ok]
          refine ⟨some .Infinity, none, by simp [server.receive.infinite_coherent], ?_⟩
          intro m h51 h58 h59
          simp [Dhcp.ServerTimesMust, h51, h58, h59, toSpecDuration, Dhcp.Duration.scale]
        | some d2 =>
          cases d2 with
          | Infinity =>
            rw [relative_timer_some_spec .Infinity .Infinity 7#u64 8#u64, bind_ok]
            refine ⟨some .Infinity, some .Infinity,
              by simp [server.receive.infinite_coherent], ?_⟩
            intro m h51 h58 h59
            simp [Dhcp.ServerTimesMust, h51, h58, h59, toSpecDuration, Dhcp.Duration.scale]
          | Seconds s2 =>
            rcases relative_timer_some_spec .Infinity (.Seconds s2) 7#u64 8#u64 with ⟨r2, hr2, _⟩
            rw [hr2, bind_ok]
            refine ⟨none, none, by simp [server.receive.infinite_coherent], ?_⟩
            intro m h51 h58 h59
            simp [Dhcp.ServerTimesMust, h51, h58, h59, toSpecDuration, Dhcp.Duration.scale]
      | Seconds s1 =>
        rcases relative_timer_some_spec .Infinity (.Seconds s1) 1#u64 2#u64 with ⟨r1, hr1, hr1v⟩
        rw [hr1, bind_ok]
        cases t2 with
        | none =>
          rw [hRelNone2, bind_ok]
          refine ⟨none, none, by simp [server.receive.infinite_coherent], ?_⟩
          intro m h51 h58 h59
          simp [Dhcp.ServerTimesMust, h51, h58, h59, toSpecDuration, Dhcp.Duration.scale]
        | some d2 =>
          cases d2 with
          | Infinity =>
            rw [relative_timer_some_spec .Infinity .Infinity 7#u64 8#u64, bind_ok]
            refine ⟨none, none, by simp [server.receive.infinite_coherent], ?_⟩
            intro m h51 h58 h59
            simp [Dhcp.ServerTimesMust, h51, h58, h59, toSpecDuration, Dhcp.Duration.scale]
          | Seconds s2 =>
            rcases relative_timer_some_spec .Infinity (.Seconds s2) 7#u64 8#u64 with ⟨r2, hr2, hr2v⟩
            rw [hr2, bind_ok]
            simp only [server.receive.infinite_coherent, bind_ok]
            by_cases h12 : r1.val < r2.val
            · refine ⟨some (.Seconds s1), some (.Seconds s2), by simp; exact h12, ?_⟩
              intro m h51 h58 h59
              have hlt : s1.val < s2.val := by omega
              simp only [Dhcp.ServerTimesMust, h51, h58, h59, toSpecDuration, Option.map_some,
                Dhcp.Duration.scale, Option.getD_some, Dhcp.durBefore]
              left
              exact ⟨decide_eq_true (by omega), trivial⟩
            · refine ⟨none, none, by simp; omega, ?_⟩
              intro m h51 h58 h59
              simp [Dhcp.ServerTimesMust, h51, h58, h59, toSpecDuration, Dhcp.Duration.scale]
  | Seconds n =>
    have hnPos : 0 < n.val := by
      by_contra h
      have h0 : n.val = 0 := by omega
      have hn0 : n = 0#u32 := UScalar.eq_of_val_eq h0
      exact hNonZero (by rw [hn0])
    by_cases hLt3 : n.val < 3
    · refine ⟨none, none, server_timers_seconds_lt3 n t1 t2 word hLt3, ?_⟩
      intro m h51 h58 h59
      simp only [Dhcp.ServerTimesMust, h51, h58, h59, toSpecDuration, Option.map_none,
        Option.getD_none, Dhcp.Duration.scale, Dhcp.durBefore]
      left
      exact ⟨decide_eq_true (by omega), decide_eq_true (by omega)⟩
    · have hnGe3 : 3 ≤ n.val := by omega
      have hnBounds : n.val < 2 ^ 32 := n.hBounds
      unfold server.receive.server_timers
      have hNotLt3 : ¬ (n < 3#u32) := by
        intro h
        have : n.val < 3 := h
        omega
      simp only [hNotLt3, ↓reduceIte]
      have hFuzz : ∃ fuzz : Std.U32,
          (if n < 16#u32 then ok 0#u32 else do let i ← n / 16#u32; word % i) = ok fuzz ∧
          (n.val < 16 → fuzz.val = 0) ∧
          (16 ≤ n.val → fuzz.val < n.val / 16) := by
        by_cases hLt16 : n.val < 16
        · have h16 : n < 16#u32 := hLt16
          refine ⟨0#u32, by simp [h16], fun _ => rfl, fun h => by omega⟩
        · have hNot16 : ¬ (n < 16#u32) := by
            intro h
            have : n.val < 16 := h
            omega
          rcases ok_of_spec
              (U32.div_spec (x := n) (y := 16#u32) (by scalar_tac)) with ⟨q, hq, hqv⟩
          have hqEq : q.val = n.val / 16 := by simpa using hqv
          have hqPos : 0 < q.val := by omega
          rcases ok_of_spec
              (U32.rem_spec (x := word) (y := q) (by scalar_tac)) with ⟨fuzz, hfuzz, hfuzzv⟩
          have hfuzzEq : fuzz.val = word.val % q.val := by simpa using hfuzzv
          refine ⟨fuzz, ?_, fun h => by omega, ?_⟩
          · simp only [hNot16, ↓reduceIte, hq, bind_ok, hfuzz]
          · intro _
            have hRemLt : word.val % q.val < q.val := Nat.mod_lt _ hqPos
            omega
      rcases hFuzz with ⟨fuzz, hfuzzEq, hfuzzSmall, hfuzzBig⟩
      rw [hfuzzEq, bind_ok]
      have hFuzzBound : fuzz.val + (7 * n.val) / 8 < n.val := by
        by_cases hLt16 : n.val < 16
        · have := hfuzzSmall hLt16
          omega
        · have := hfuzzBig (by omega)
          omega
      rcases ok_of_spec
          (U32.div_spec (x := n) (y := 2#u32) (by scalar_tac)) with ⟨half, hhalf, hhalfv⟩
      have hhalfEq : half.val = n.val / 2 := by simpa using hhalfv
      rcases ok_of_spec
          (U32.add_spec (x := half) (y := fuzz) (by scalar_tac)) with ⟨i1, hi1, hi1v⟩
      have hi1Eq : i1.val = half.val + fuzz.val := by simpa using hi1v
      rcases seven_eighths_spec n with ⟨i2, hi2, hi2v⟩
      rcases ok_of_spec
          (U32.add_spec (x := i2) (y := fuzz) (by scalar_tac)) with ⟨i3, hi3, hi3v⟩
      have hi3Eq : i3.val = i2.val + fuzz.val := by simpa using hi3v
      rw [hhalf, bind_ok, hi1, bind_ok, hi2, bind_ok, hi3, bind_ok]
      have hDefaultOrd : i1.val < i3.val ∧ i3.val < n.val := by omega
      have hCont : ∀ first second : Duration,
          ∃ r1 r2,
            (do
              let b ← server.receive.timers_ordered (Duration.Seconds n) first second
              if b = true then ok (some first, some second)
              else ok (some (Duration.Seconds i1), some (Duration.Seconds i3))) = ok (r1, r2) ∧
            ∀ m : Dhcp.Message,
              m.durationOpt 51 = some (toSpecDuration (Duration.Seconds n)) →
              m.durationOpt 58 = r1.map toSpecDuration →
              m.durationOpt 59 = r2.map toSpecDuration →
              Dhcp.ServerTimesMust m := by
        intro first second
        rcases timers_ordered_seconds_spec n first second with ⟨b, hb, hbImp⟩
        rw [hb, bind_ok]
        cases b with
        | true =>
          rcases hbImp rfl with ⟨s1, s2, hfs1, hss2, h12, h2n⟩
          refine ⟨some first, some second, rfl, ?_⟩
          intro m h51 h58 h59
          rw [hfs1] at h58
          rw [hss2] at h59
          simp only [Dhcp.ServerTimesMust, h51, h58, h59, toSpecDuration, Option.map_some,
            Dhcp.Duration.scale, Option.getD_some, Dhcp.durBefore]
          left
          exact ⟨decide_eq_true (by omega), decide_eq_true (by omega)⟩
        | false =>
          refine ⟨some (.Seconds i1), some (.Seconds i3), rfl, ?_⟩
          intro m h51 h58 h59
          simp only [Dhcp.ServerTimesMust, h51, h58, h59, toSpecDuration, Option.map_some,
            Dhcp.Duration.scale, Option.getD_some, Dhcp.durBefore]
          left
          exact ⟨decide_eq_true (by omega), decide_eq_true (by omega)⟩
      cases t1 <;> cases t2 <;> simp only [bind_ok] <;> exact hCont _ _

/-! ## 3. `on_subnet` -/

private theorem u32_ofNat_toBitVec (x : Std.U32) : (UInt32.ofNat x.val).toBitVec = x.bv := by
  change BitVec.ofNat 32 x.bv.toNat = x.bv
  rw [BitVec.ofNat_toNat]
  rfl

private theorem u32_and_toUInt32 (a b : Std.U32) :
    UInt32.ofNat (a &&& b).val = UInt32.ofNat a.val &&& UInt32.ofNat b.val := by
  apply UInt32.eq_of_toBitVec_eq
  rw [u32_ofNat_toBitVec, UInt32.toBitVec_and, u32_ofNat_toBitVec, u32_ofNat_toBitVec]
  rfl

/-- `server.receive.on_subnet` returns `ok` of the exact masked-equality check
matching `Dhcp.ServerConfig.onSubnet` (RFC 2131 §4.3.2). -/
theorem on_subnet_spec (pool : server.Pool) (addr : Std.U32) :
    server.receive.on_subnet pool addr =
      ok (decide ((UInt32.ofNat addr.val &&& UInt32.ofNat pool.mask.val) =
        (UInt32.ofNat pool.network.val &&& UInt32.ofNat pool.mask.val))) := by
  unfold server.receive.on_subnet
  simp only [lift, bind_ok, ok.injEq, decide_eq_decide]
  rw [← u32_and_toUInt32 addr pool.mask, ← u32_and_toUInt32 pool.network pool.mask]
  constructor
  · intro h
    rw [h]
  · intro h
    apply UScalar.eq_of_val_eq
    have := congrArg UInt32.toNat h
    rw [u32_ofNat_toNat, u32_ofNat_toNat] at this
    exact this

/-- Direct link from `server.receive.on_subnet` to `Dhcp.ServerConfig.onSubnet`
when `cfg.subnetOf` masks addresses by `pool.mask`. -/
theorem on_subnet_iff_spec (cfg : Dhcp.ServerConfig) (pool : server.Pool) (addr : Std.U32)
    (hMask : ∀ a : Dhcp.IPv4, cfg.subnetOf a = a &&& UInt32.ofNat pool.mask.val) :
    server.receive.on_subnet pool addr = ok true ↔
      cfg.onSubnet (UInt32.ofNat pool.network.val) (UInt32.ofNat addr.val) := by
  rw [on_subnet_spec]
  simp only [ok.injEq, decide_eq_true_eq, Dhcp.ServerConfig.onSubnet, hMask]
  exact eq_comm

/-! ## 4. `reply_base` -/

private theorem usize_max_gt3 : 3 < Usize.max := by
  scalar_tac

private theorem diagnostic_spec (kind : server.ReplyType) :
    ∃ v, server.reply.diagnostic kind = ok v ∧
      v.val = match kind with
        | .Nak => [78#u8, 65#u8, 75#u8]
        | .Offer | .Ack => [79#u8, 75#u8] := by
  have hMax : 3 < Usize.max := usize_max_gt3
  unfold server.reply.diagnostic
  cases kind with
  | Nak =>
    simp only [bind_ok, ↓reduceIte]
    rcases ok_of_spec
        (alloc.vec.Vec.push_spec (alloc.vec.Vec.new Std.U8) 78#u8 (by simp; omega)) with ⟨t1, ht1, ht1v⟩
    rcases ok_of_spec
        (alloc.vec.Vec.push_spec t1 65#u8 (by rw [ht1v]; simp; omega)) with ⟨t2, ht2, ht2v⟩
    rcases ok_of_spec
        (alloc.vec.Vec.push_spec t2 75#u8 (by rw [ht2v, ht1v]; simp; omega)) with ⟨t3, ht3, ht3v⟩
    rw [ht1, bind_ok, ht2, bind_ok, ht3]
    exact ⟨t3, rfl, by simp [ht3v, ht2v, ht1v]⟩
  | Offer =>
    simp only [bind_ok, Bool.false_eq_true, ↓reduceIte]
    rcases ok_of_spec
        (alloc.vec.Vec.push_spec (alloc.vec.Vec.new Std.U8) 79#u8 (by simp; omega)) with ⟨t1, ht1, ht1v⟩
    rcases ok_of_spec
        (alloc.vec.Vec.push_spec t1 75#u8 (by rw [ht1v]; simp; omega)) with ⟨t2, ht2, ht2v⟩
    rw [ht1, bind_ok, ht2]
    exact ⟨t2, rfl, by simp [ht2v, ht1v]⟩
  | Ack =>
    simp only [bind_ok, Bool.false_eq_true, ↓reduceIte]
    rcases ok_of_spec
        (alloc.vec.Vec.push_spec (alloc.vec.Vec.new Std.U8) 79#u8 (by simp; omega)) with ⟨t1, ht1, ht1v⟩
    rcases ok_of_spec
        (alloc.vec.Vec.push_spec t1 75#u8 (by rw [ht1v]; simp; omega)) with ⟨t2, ht2, ht2v⟩
    rw [ht1, bind_ok, ht2]
    exact ⟨t2, rfl, by simp [ht2v, ht1v]⟩

/-- `server.reply.reply_base` always succeeds and populates every field according
to RFC 2131 Table 3 and RFC 6842 §3 (`xid`, `htype`, `hw_addr`, `giaddr`,
`broadcast`, `server_id`, `ciaddr` copied only for ACK to DHCPREQUEST else 0,
`siaddr`/`server_name`/`boot_file` cleared in NAK, and `client_id` echoed
unaltered). -/
theorem reply_base_spec
    (config : server.ServerConfig) (request : server.reply.Request)
    (kind : server.ReplyType) (own : Std.U32) :
    ∃ r,
      server.reply.reply_base config request kind own = ok r ∧
      r.kind = kind ∧
      r.htype = request.htype ∧
      r.hw_addr = request.hw_addr ∧
      r.xid = request.xid ∧
      r.broadcast = (request.broadcast ||
        (match kind with | .Nak => request.giaddr != 0#u32 | .Offer | .Ack => false)) ∧
      r.ciaddr = (match kind, request.kind with
        | .Ack, .Request => request.ciaddr
        | _, _ => 0#u32) ∧
      r.yiaddr = 0#u32 ∧
      r.siaddr = (match kind with
        | .Nak => 0#u32
        | .Offer | .Ack => config.boot_server) ∧
      r.giaddr = request.giaddr ∧
      r.server_id = own ∧
      r.lease_time = none ∧
      r.renewal_time = none ∧
      r.rebinding_time = none ∧
      r.client_id = request.client_id ∧
      r.parameters.val = [] ∧
      r.server_name.val = (match kind with
        | .Nak => []
        | .Offer | .Ack => config.server_name.val) ∧
      r.boot_file.val = (match kind with
        | .Nak => []
        | .Offer | .Ack => config.boot_file.val) ∧
      r.diagnostic.map (·.val) = some (match kind with
        | .Nak => [78#u8, 65#u8, 75#u8]
        | .Offer | .Ack => [79#u8, 75#u8]) := by
  have hClientId : server.reply.client_id request = ok request.client_id := by
    unfold server.reply.client_id
    cases h : request.client_id with
    | none => rfl
    | some id =>
      dsimp only
      rw [clone_vec_u8, bind_ok]
  have hCiaddr : server.reply.reply_ciaddr request kind =
      ok (match (generalizing := false) kind, request.kind with
        | .Ack, .Request => request.ciaddr
        | _, _ => 0#u32) := by
    unfold server.reply.reply_ciaddr
    cases kind <;> cases request.kind <;> simp [bind_ok]
  have hBootServer : server.reply.boot_server config kind =
      ok (match (generalizing := false) kind with | .Nak => 0#u32 | .Offer | .Ack => config.boot_server) := by
    unfold server.reply.boot_server
    cases kind <;> simp [bind_ok]
  have hBootNames : ∃ sn bf, server.reply.boot_names config kind = ok (sn, bf) ∧
      sn.val = (match (generalizing := false) kind with | .Nak => [] | .Offer | .Ack => config.server_name.val) ∧
      bf.val = (match (generalizing := false) kind with | .Nak => [] | .Offer | .Ack => config.boot_file.val) := by
    unfold server.reply.boot_names
    cases kind with
    | Nak =>
      exact ⟨alloc.vec.Vec.new Std.U8, alloc.vec.Vec.new Std.U8, by simp [bind_ok], rfl, rfl⟩
    | Offer =>
      simp only [bind_ok, Bool.false_eq_true, ↓reduceIte, clone_vec_u8]
      exact ⟨config.server_name, config.boot_file, rfl, rfl, rfl⟩
    | Ack =>
      simp only [bind_ok, Bool.false_eq_true, ↓reduceIte, clone_vec_u8]
      exact ⟨config.server_name, config.boot_file, rfl, rfl, rfl⟩
  rcases hBootNames with ⟨sn, bf, hbn, hsn, hbf⟩
  rcases diagnostic_spec kind with ⟨diag, hdiag, hdiagv⟩
  unfold server.reply.reply_base
  simp only [hbn, bind_ok, uncurry]
  cases hrb : request.broadcast with
  | true =>
    simp only [↓reduceIte, bind_ok, uncurry, clone_vec_u8, hCiaddr, hBootServer, hClientId, hdiag]
    exact ⟨_, rfl, rfl, rfl, rfl, rfl, by simp, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      hsn, hbf, by simp [hdiagv]⟩
  | false =>
    cases kind with
    | Offer =>
      simp only [Bool.false_eq_true, ↓reduceIte, bind_ok, uncurry, clone_vec_u8,
        hCiaddr, hBootServer, hClientId, hdiag]
      exact ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        hsn, hbf, by simp [hdiagv]⟩
    | Ack =>
      simp only [Bool.false_eq_true, ↓reduceIte, bind_ok, uncurry, clone_vec_u8,
        hCiaddr, hBootServer, hClientId, hdiag]
      exact ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        hsn, hbf, by simp [hdiagv]⟩
    | Nak =>
      simp only [Bool.false_eq_true, ↓reduceIte, bind_ok, uncurry, clone_vec_u8,
        hCiaddr, hBootServer, hClientId, hdiag]
      exact ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        hsn, hbf, by simp [hdiagv]⟩

/-! ## 5. `Server.tick` -/

private theorem limit_spec : ∃ lim : Std.U64, LIMIT = ok lim ∧ lim.val = 2 ^ 62 := by
  unfold LIMIT
  rcases ok_of_spec (U64.ShiftLeft_IScalar_spec 1#u64 62#i32 (by decide) (by decide)) with
    ⟨lim, hlim, hval, _⟩
  refine ⟨lim, hlim, ?_⟩
  rw [hval]
  simp [U64.size, U64.numBits, IScalar.toNat]

private theorem expire_bindings_loop_spec (now : Std.U64) :
    ∀ k (bindings : Slice server.Binding) (i : Std.Usize),
      i.val ≤ bindings.val.length →
      bindings.val.length - i.val = k →
      ∃ s',
        server.expire_bindings_loop bindings now i = ok s' ∧
        s'.val.length = bindings.val.length ∧
        (∀ j, j < i.val → s'.val[j]? = bindings.val[j]?) ∧
        (∀ j, i.val ≤ j → j < bindings.val.length →
          s'.val[j]? = bindings.val[j]?.map (fun b =>
            match b.expires with
            | some t => if t.val ≤ now.val then { b with activity := .Inactive } else b
            | none => b)) := by
  intro k
  induction k with
  | zero =>
    intro bindings i hi hk
    have hEq : i.val = bindings.val.length := by omega
    rw [server.expire_bindings_loop.eq_def]
    have hNotLt : ¬ (i < Slice.len bindings) := by
      intro h
      have : i.val < bindings.val.length := h
      omega
    simp only [hNotLt, ↓reduceIte]
    exact ⟨bindings, rfl, rfl, fun _ _ => rfl, fun j hj1 hj2 => by omega⟩
  | succ k ih =>
    intro bindings i hi hk
    have hLt : i.val < bindings.val.length := by omega
    have hBound : bindings.val.length ≤ Usize.max := bindings.property
    rw [server.expire_bindings_loop.eq_def]
    have hLtU : i < Slice.len bindings := hLt
    simp only [hLtU, ↓reduceIte]
    rcases ok_of_spec (Slice.index_usize_spec bindings i hLt) with ⟨b, hb, hbv⟩
    rw [hb, bind_ok]
    have hIdx : bindings.val[i.val]? = some b := by
      rw [List.getElem?_eq_getElem hLt, hbv]
    rcases ok_of_spec (Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac)) with ⟨i2, hi2, hi2v⟩
    have hi2Eq : i2.val = i.val + 1 := by simpa using hi2v
    unfold reached
    cases hExp : b.expires with
    | none =>
      simp only [bind_ok, Bool.false_eq_true, ↓reduceIte, hi2]
      rcases ih bindings i2 (by omega) (by omega) with ⟨s', hs', hlen, hPre, hPost⟩
      refine ⟨s', hs', hlen, ?_, ?_⟩
      · intro j hj
        exact hPre j (by omega)
      · intro j hj1 hj2
        by_cases hji : j = i.val
        · subst hji
          rw [hPre i.val (by omega), hIdx]
          simp [hExp]
        · exact hPost j (by omega) hj2
    | some t =>
      simp only [bind_ok]
      by_cases hLe : t.val ≤ now.val
      · have hLeU : decide (t ≤ now) = true := decide_eq_true hLe
        simp only [hLeU, ↓reduceIte]
        rcases ok_of_spec (Slice.index_mut_usize_spec bindings i hLt) with ⟨⟨b2, back⟩, hmut, hb2v, hback⟩
        simp +zeta only [hmut, hi2, bind_ok]
        have hb2Eq : b2 = b := by rw [hb2v, hbv]
        let b' : server.Binding := { b2 with activity := .Inactive }
        let s : Slice server.Binding := back b'
        have hsEq : s = bindings.set i b' := by simp [s, hback]
        have hsLen : s.val.length = bindings.val.length := by simp [hsEq]
        rcases ih s i2 (by omega) (by omega) with ⟨s', hs', hlen, hPre, hPost⟩
        refine ⟨s', hs', by omega, ?_, ?_⟩
        · intro j hj
          rw [hPre j (by omega), hsEq, Slice.set_val_eq, List.getElem?_set_ne (by omega)]
        · intro j hj1 hj2
          by_cases hji : j = i.val
          · subst hji
            rw [hPre i.val (by omega), hsEq, Slice.set_val_eq, List.getElem?_set_self hLt, hIdx]
            simp [b', hb2Eq, hExp, hLe]
          · rw [hPost j (by omega) (by omega), hsEq, Slice.set_val_eq,
              List.getElem?_set_ne (by omega)]
      · have hNotLeU : decide (t ≤ now) = false := decide_eq_false hLe
        simp only [hNotLeU, Bool.false_eq_true, ↓reduceIte, hi2, bind_ok]
        rcases ih bindings i2 (by omega) (by omega) with ⟨s', hs', hlen, hPre, hPost⟩
        refine ⟨s', hs', hlen, ?_, ?_⟩
        · intro j hj
          exact hPre j (by omega)
        · intro j hj1 hj2
          by_cases hji : j = i.val
          · subst hji
            rw [hPre i.val (by omega), hIdx]
            simp [hExp, hLe]
          · exact hPost j (by omega) hj2

private theorem into_iter_next_nil {T : Type _} (v : alloc.vec.into_iter.IntoIter T) (h : v.val = []) :
    alloc.vec.into_iter.IteratorIntoIter.next v = ok (none, v) := by
  unfold alloc.vec.into_iter.IteratorIntoIter.next
  split
  · rfl
  · rename_i hd tl heq
    rw [h] at heq
    cases heq

private theorem into_iter_next_cons {T : Type _} (v : alloc.vec.into_iter.IntoIter T)
    (hd : T) (tl : List T) (h : v.val = hd :: tl) (hBound : tl.length ≤ Usize.max) :
    alloc.vec.into_iter.IteratorIntoIter.next v =
      ok (some hd, alloc.vec.Vec.from tl hBound) := by
  unfold alloc.vec.into_iter.IteratorIntoIter.next
  split
  · rename_i heq
    rw [h] at heq
    cases heq
  · rename_i hd' tl' heq
    rw [h] at heq
    cases heq
    rfl

private theorem held_offers_loop_spec (now : Std.U64) :
    ∀ n (iter : alloc.vec.into_iter.IntoIter server.HeldOffer)
      (kept : alloc.vec.Vec server.HeldOffer),
      iter.val.length = n →
      kept.val.length + iter.val.length ≤ Usize.max →
      ∃ v,
        server.held_offers_loop iter now kept = ok v ∧
        v.val = kept.val ++ iter.val.filter (fun o => decide (now.val < o.held_until.val)) := by
  intro n
  induction n with
  | zero =>
    intro iter kept hLen hCap
    have hNil : iter.val = [] := List.eq_nil_of_length_eq_zero hLen
    refine ⟨kept, ?_, by rw [hNil]; simp⟩
    rw [server.held_offers_loop.eq_def, into_iter_next_nil iter hNil, bind_ok]
    rfl
  | succ n ih =>
    intro iter kept hLen hCap
    cases hIter : iter.val with
    | nil =>
      simp [hIter] at hLen
    | cons hd tl =>
      have hTlLen : tl.length = n := by
        simp [hIter] at hLen
        exact hLen
      have hTlBound : tl.length ≤ Usize.max := by
        have := iter.property
        simp [hIter] at this
        omega
      let iter1 : alloc.vec.into_iter.IntoIter server.HeldOffer :=
        alloc.vec.Vec.from tl hTlBound
      have hIter1Len : iter1.val.length = n := by simpa [iter1] using hTlLen
      have hNext : alloc.vec.into_iter.IteratorIntoIter.next iter = ok (some hd, iter1) :=
        into_iter_next_cons iter hd tl hIter hTlBound
      have hStep : server.held_offers_loop iter now kept =
          if now < hd.held_until then
            (do let kept1 ← alloc.vec.Vec.push kept hd; server.held_offers_loop iter1 now kept1)
          else server.held_offers_loop iter1 now kept := by
        rw [server.held_offers_loop.eq_def, hNext, bind_ok]
        rfl
      rw [hStep]
      by_cases hLt : now.val < hd.held_until.val
      · have hLtU : now < hd.held_until := hLt
        simp only [hLtU, ↓reduceIte]
        have hKeptLt : kept.val.length < Usize.max := by
          simp [hIter] at hCap
          omega
        rcases ok_of_spec (alloc.vec.Vec.push_spec kept hd hKeptLt) with ⟨kept1, hPush, hPushVal⟩
        rw [hPush, bind_ok]
        have hCap1 : kept1.val.length + iter1.val.length ≤ Usize.max := by
          rw [hPushVal]
          simp [iter1, hIter] at hCap ⊢
          omega
        rcases ih iter1 kept1 hIter1Len hCap1 with ⟨v, hv, hvv⟩
        refine ⟨v, hv, ?_⟩
        rw [hvv, hPushVal]
        simp [iter1, hLt, List.append_assoc]
      · have hNotLtU : ¬ (now < hd.held_until) := hLt
        simp only [hNotLtU, ↓reduceIte]
        have hCap1 : kept.val.length + iter1.val.length ≤ Usize.max := by
          simp [iter1, hIter] at hCap ⊢
          omega
        rcases ih iter1 kept hIter1Len hCap1 with ⟨v, hv, hvv⟩
        refine ⟨v, hv, ?_⟩
        rw [hvv]
        simp [iter1, hLt]

/-- `server.Server.tick` advances the clock within `LIMIT = 2^62`, marks every
binding whose expiry is at or before the new clock as `.Inactive`, and drops
every held offer whose `held_until` is at or before the new clock. -/
theorem server_tick_spec
    {B : Type _} {OUT : Std.Usize}
    (self : server.Server B OUT) (milliseconds : Std.U64)
    (hNow : self.now.val ≤ 2 ^ 62)
    (hMs : milliseconds.val ≤ 2 ^ 62 - self.now.val) :
    ∃ self',
      server.Server.tick self milliseconds = ok (.Consumed, self') ∧
      self'.now.val = self.now.val + milliseconds.val ∧
      self'.bindings.val.length = self.bindings.val.length ∧
      (∀ b ∈ self'.bindings.val, ∀ t,
        b.expires = some t → t.val ≤ self'.now.val → b.activity = .Inactive) ∧
      self'.offers.val =
        self.offers.val.filter (fun o => decide (self'.now.val < o.held_until.val)) ∧
      (∀ o ∈ self'.offers.val, self'.now.val < o.held_until.val) := by
  unfold server.Server.tick
  rcases limit_spec with ⟨lim, hLim, hLimVal⟩
  rw [hLim, bind_ok]
  have hNotGt1 : ¬ (self.now > lim) := by
    intro h
    have : lim.val < self.now.val := h
    omega
  simp only [hNotGt1, ↓reduceIte]
  rcases ok_of_spec (U64.sub_spec (x := lim) (y := self.now) (by omega)) with ⟨rem, hRem, hRemVal⟩
  rw [hRem, bind_ok]
  have hNotGt2 : ¬ (milliseconds > rem) := by
    intro h
    have : rem.val < milliseconds.val := h
    omega
  simp only [hNotGt2, ↓reduceIte]
  rcases ok_of_spec (U64.add_spec (x := self.now) (y := milliseconds) (by scalar_tac)) with
    ⟨now', hNow', hNow'Val⟩
  rw [hNow', bind_ok]
  rcases expire_bindings_loop_spec now' self.bindings.slice.val.length self.bindings.slice 0#usize
      (by simp) (by simp) with ⟨s1, hs1, hs1Len, _, hs1Post⟩
  have hCap : (alloc.vec.Vec.new server.HeldOffer).val.length + self.offers.val.length ≤ Usize.max := by
    simp [alloc.vec.Vec.new]
  let offersIter : alloc.vec.into_iter.IntoIter server.HeldOffer := self.offers
  rcases held_offers_loop_spec now' offersIter.val.length offersIter
      (alloc.vec.Vec.new server.HeldOffer) rfl hCap with ⟨v, hv, hvv⟩
  have hHeld : server.held_offers self.offers now' = ok v := by
    unfold server.held_offers
    rw [show alloc.vec.IntoIteratorVec.into_iter self.offers = ok offersIter from rfl, bind_ok]
    exact hv
  have hBody :
      ((do
        let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut self.bindings)
        let s1 ← server.expire_bindings s now'
        let (offers, _) := core.mem.replace self.offers (alloc.vec.Vec.new server.HeldOffer)
        let v ← server.held_offers offers now'
        let v1 := deref_mut_back s1
        ok (server.ServerObservation.Consumed,
          { self with now := now', bindings := v1, offers := v })) :
        Result ((server.ServerObservation B) × (server.Server B OUT))) =
      (do
        let s1 ← server.expire_bindings self.bindings.slice now'
        let v ← server.held_offers self.offers now'
        ok (server.ServerObservation.Consumed,
          { self with now := now', bindings := { slice := s1 }, offers := v })) := by
    simp only [lift, bind_ok, alloc.vec.Vec.deref_mut, core.mem.replace]
    rfl
  rw [hBody]
  unfold server.expire_bindings
  rw [hs1, bind_ok, hHeld, bind_ok]
  refine ⟨{ self with now := now', bindings := { slice := s1 }, offers := v }, rfl, ?_, ?_, ?_, ?_, ?_⟩
  · exact hNow'Val
  · exact hs1Len
  · intro b hb t hExp hLe
    change b ∈ s1.val at hb
    change t.val ≤ now'.val at hLe
    rw [List.mem_iff_getElem] at hb
    rcases hb with ⟨j, hj, rfl⟩
    have hjOrig : j < self.bindings.slice.val.length := by omega
    have hPost := hs1Post j (Nat.zero_le j) hjOrig
    rw [List.getElem?_eq_getElem hj, List.getElem?_eq_getElem hjOrig] at hPost
    simp only [Option.map_some, Option.some.injEq] at hPost
    set orig := self.bindings.slice.val[j]'hjOrig
    cases hOrigExp : orig.expires with
    | none =>
      simp only [hOrigExp] at hPost
      rw [hPost] at hExp
      simp [hOrigExp] at hExp
    | some t0 =>
      simp only [hOrigExp] at hPost
      by_cases hT0 : t0.val ≤ now'.val
      · simp only [hT0, ↓reduceIte] at hPost
        rw [hPost]
      · simp only [hT0, ↓reduceIte] at hPost
        rw [hPost] at hExp
        rw [hOrigExp] at hExp
        cases hExp
        exact False.elim (hT0 hLe)
  · simpa [alloc.vec.Vec.new] using hvv
  · intro o ho
    have hFilt : o ∈ self.offers.val.filter (fun o => decide (now'.val < o.held_until.val)) := by
      simpa [alloc.vec.Vec.new, hvv] using ho
    exact of_decide_eq_true (List.mem_filter.mp hFilt).2

/-- Corollary connecting `server.Server.tick` directly to `Dhcp.OfferReclaimShould`
(RFC 2131 §3.1 step 2, §4.3.2): every address whose held offers have timed out
by `self'.now` is no longer recorded as offered after `tick`. -/
theorem server_tick_offer_reclaim
    {B : Type _} {OUT : Std.Usize}
    (self : server.Server B OUT) (milliseconds : Std.U64)
    (keyOf : server.ClientKey → Dhcp.ClientKey)
    (hNow : self.now.val ≤ 2 ^ 62)
    (hMs : milliseconds.val ≤ 2 ^ 62 - self.now.val) :
    ∃ self',
      server.Server.tick self milliseconds = ok (.Consumed, self') ∧
      ∀ db' : Dhcp.ServerDb,
        db'.offered = offeredView self' keyOf →
        Dhcp.OfferReclaimShould
          (fun a => ∀ o ∈ self.offers.val,
            UInt32.ofNat o.address.val = a → o.held_until.val ≤ self'.now.val)
          db' := by
  rcases server_tick_spec self milliseconds hNow hMs with
    ⟨self', hTick, _, _, _, hOffersEq, _⟩
  refine ⟨self', hTick, ?_⟩
  intro db' hDb a hTimedOut
  rw [hDb]
  unfold offeredView
  cases hFind : self'.offers.val.find? (fun o => decide (UInt32.ofNat o.address.val = a)) with
  | none => rfl
  | some o =>
    have hMem : o ∈ self'.offers.val := List.mem_of_find?_eq_some hFind
    have hFindPred : decide (UInt32.ofNat o.address.val = a) = true :=
      List.find?_some (p := fun o : server.HeldOffer => decide (UInt32.ofNat o.address.val = a)) hFind
    have hAddr : UInt32.ofNat o.address.val = a := of_decide_eq_true hFindPred
    rw [hOffersEq, List.mem_filter] at hMem
    have hLt : self'.now.val < o.held_until.val := of_decide_eq_true hMem.2
    have hLe : o.held_until.val ≤ self'.now.val := hTimedOut o hMem.1 hAddr
    omega

/-! ## 6. Full `ServerSendMust` for `reply_base` across all `ServerSend` kinds -/

private theorem durationOpt_51_be32 (w : Std.U32) :
    ((Dhcp.kindOf 51).bind (fun k => k.decode (DhcpEngineSend.be32Bytes w))).isSome = true := by
  simp [Dhcp.kindOf, Dhcp.Kind.decode, Dhcp.Kind.lengthOk, DhcpEngineSend.be32Bytes]

/-- `server.reply.reply_base` builds a reply whose full `replyToSpecMsg` (reading
all 18 fields of `server.Reply`, including `lease_time`, `renewal_time`,
`rebinding_time`, `parameters`, `hw_addr`, `server_name`, `boot_file`) satisfies
`Dhcp.ServerSendMust` for every `Dhcp.ServerSend` variant (`.nak`, `.ackInform`,
`.offer`, `.ackRequest`) — RFC 2131 Table 3, §4.3.2, RFC 6842 §3. -/
theorem reply_base_all_send_must
    (selfAddr : Dhcp.IPv4 → Prop)
    (config : server.ServerConfig) (request : server.reply.Request) (own : Std.U32)
    (s : Dhcp.ServerSend) (yi : Std.U32) (lease : Duration)
    (hOwn : selfAddr (UInt32.ofNat own.val))
    (hReqType : s.req.msgType = some s.reqType)
    (hReqKind : match s with
      | .offer _ => request.kind = .Discover
      | .ackRequest _ => request.kind = .Request ∧ s.req.requestAddr = some (UInt32.ofNat yi.val)
      | .ackInform _ => request.kind = .Inform
      | .nak _ => True)
    (hHtype : (⟨request.htype.bv⟩ : UInt8) = s.req.htype)
    (hHlen : UInt8.ofNat request.hw_addr.val.length = s.req.hlen)
    (hChaddr : (toSpecBytes request.hw_addr).take 16 ++
        List.replicate (16 - request.hw_addr.val.length) 0 = s.req.chaddr)
    (hXid : UInt32.ofNat request.xid.val = s.req.xid)
    (hCiaddr : UInt32.ofNat request.ciaddr.val = s.req.ciaddr)
    (hBcast : request.broadcast = s.req.broadcast)
    (hGiaddr : UInt32.ofNat request.giaddr.val = s.req.giaddr)
    (hCid : request.client_id.map toSpecBytes = s.req.opts 61) :
    let rk : server.ReplyType := match s with
      | .offer _ => .Offer | .ackRequest _ | .ackInform _ => .Ack | .nak _ => .Nak
    ∃ r,
      server.reply.reply_base config request rk own = ok r ∧
      Dhcp.ServerSendMust selfAddr s
        (replyToSpecMsg (match s with
          | .offer _ | .ackRequest _ => { r with yiaddr := yi, lease_time := some lease }
          | .ackInform _ | .nak _ => r)) := by
  intro rk
  obtain ⟨r, hr, hkind, hht, hhw, hxid, hbc, hci, hyi, hsi, hgi, hsid, hlt, hrt, hrbt, hcid,
      hparams, -, -, -⟩ := reply_base_spec config request rk own
  refine ⟨r, hr, ?_⟩
  have hgiNe : (request.giaddr != 0#u32) = (s.req.giaddr != 0) := by
    rw [Bool.eq_iff_iff, bne_iff_ne, bne_iff_ne, ← hGiaddr]
    constructor
    · intro hne h0
      apply hne
      apply UScalar.eq_of_val_eq
      have := congrArg UInt32.toNat h0
      rw [u32_ofNat_toNat] at this
      exact this
    · intro hne heq
      rw [heq] at hne
      exact hne rfl
  have h54 : (Dhcp.Message.serverId (replyToSpecMsg r)) = some (UInt32.ofNat own.val) := by
    simp only [Dhcp.Message.serverId, Dhcp.Message.addrOpt, Dhcp.Message.value, replyToSpecMsg,
      Dhcp.kindOf, Dhcp.Kind.decode, Dhcp.Kind.lengthOk, hsid]
    exact congrArg some (DhcpEngineSend.word32_be32Bytes own)
  have h54' : (Dhcp.Message.serverId
      (replyToSpecMsg { r with yiaddr := yi, lease_time := some lease })) =
      some (UInt32.ofNat own.val) := by
    simp only [Dhcp.Message.serverId, Dhcp.Message.addrOpt, Dhcp.Message.value, replyToSpecMsg,
      Dhcp.kindOf, Dhcp.Kind.decode, Dhcp.Kind.lengthOk, hsid]
    exact congrArg some (DhcpEngineSend.word32_be32Bytes own)
  cases s with
  | nak req =>
    dsimp only [rk, Dhcp.ServerSendMust, Dhcp.ServerSend.req, Dhcp.ServerSend.reqType,
      Dhcp.ServerSend.type] at hReqType hHtype hHlen hChaddr hXid hCiaddr hBcast hGiaddr hCid hgiNe ⊢
    have hci0 : UInt32.ofNat r.ciaddr.val = 0 := by rw [hci]; rfl
    have hyi0 : UInt32.ofNat r.yiaddr.val = 0 := by rw [hyi]; rfl
    have hsi0 : UInt32.ofNat r.siaddr.val = 0 := by rw [hsi]; rfl
    have hmt : (replyToSpecMsg r).msgType = some Dhcp.MessageType.nak := by
      simp only [Dhcp.Message.msgType, Dhcp.Message.value, replyToSpecMsg, hkind]; rfl
    refine ⟨hReqType, rfl, by simp [replyToSpecMsg, hht, hHtype],
      by simp [replyToSpecMsg, hhw, hHlen], rfl, by simp [replyToSpecMsg, hxid, hXid], rfl,
      by simp [replyToSpecMsg, hci0], ⟨by simp [replyToSpecMsg, hyi0], by simp [replyToSpecMsg, hsi0]⟩,
      Or.inl rfl, ?_, by simp [replyToSpecMsg, hgi, hGiaddr],
      by simp [replyToSpecMsg, hhw, hChaddr], hmt,
      ?_, ?_, ⟨UInt32.ofNat own.val, h54, hOwn⟩, trivial⟩
    · change if (req.giaddr != 0) = true then r.broadcast = true else r.broadcast = req.broadcast
      have hbc' : r.broadcast = (request.broadcast || (request.giaddr != 0#u32)) := hbc
      rw [hbc', hgiNe]
      cases (req.giaddr != 0) <;> simp [hBcast]
    · intro c
      simp only [Dhcp.serverOptionRule, Dhcp.Message.has, Dhcp.ServerSend.req, replyToSpecMsg,
        hkind, hlt, hrt, hrbt, hcid, hCid, hparams, List.find?_nil, Option.map_none]
      generalize c.toNat = n
      split
      · trivial
      · trivial
      · trivial
      · trivial
      · trivial
      · trivial
      · trivial
      · trivial
      · trivial
      · trivial
      · trivial
      · by_cases hs : (req.opts 61).isSome = true <;> simp [hs, Dhcp.Req.mustHold]
      · simp [Dhcp.Req.mustHold]
    · intro id hid
      have h61 : (61 : UInt8).toNat = 61 := rfl
      simp only [replyToSpecMsg, h61, hcid, hCid]
      exact hid
  | ackInform req =>
    dsimp only [rk, Dhcp.ServerSendMust, Dhcp.ServerSend.req, Dhcp.ServerSend.reqType,
      Dhcp.ServerSend.type] at hReqType hReqKind hHtype hHlen hChaddr hXid hCiaddr hBcast hGiaddr hCid ⊢
    have hci0 : UInt32.ofNat r.ciaddr.val = 0 := by rw [hci, hReqKind]; rfl
    have hmt : (replyToSpecMsg r).msgType = some Dhcp.MessageType.ack := by
      simp only [Dhcp.Message.msgType, Dhcp.Message.value, replyToSpecMsg, hkind]; rfl
    refine ⟨hReqType, rfl, by simp [replyToSpecMsg, hht, hHtype],
      by simp [replyToSpecMsg, hhw, hHlen], rfl, by simp [replyToSpecMsg, hxid, hXid], rfl,
      Or.inr (by simp [replyToSpecMsg, hci0]), trivial, Or.inl rfl,
      by simp [replyToSpecMsg, hbc, hBcast], by simp [replyToSpecMsg, hgi, hGiaddr],
      by simp [replyToSpecMsg, hhw, hChaddr], hmt,
      ?_, ?_, ⟨UInt32.ofNat own.val, h54, hOwn⟩, trivial⟩
    · intro c
      simp only [Dhcp.serverOptionRule, Dhcp.Message.has, Dhcp.ServerSend.req, replyToSpecMsg,
        hkind, hlt, hrt, hrbt, hcid, hCid, hparams, List.find?_nil, Option.map_none]
      generalize c.toNat = n
      split
      · trivial
      · trivial
      · trivial
      · trivial
      · trivial
      · trivial
      · trivial
      · trivial
      · trivial
      · trivial
      · trivial
      · by_cases hs : (req.opts 61).isSome = true <;> simp [hs, Dhcp.Req.mustHold]
      · simp [Dhcp.Req.mustHold]
    · intro id hid
      have h61 : (61 : UInt8).toNat = 61 := rfl
      simp only [replyToSpecMsg, h61, hcid, hCid]
      exact hid
  | offer req =>
    dsimp only [rk, Dhcp.ServerSendMust, Dhcp.ServerSend.req, Dhcp.ServerSend.reqType,
      Dhcp.ServerSend.type] at hReqType hReqKind hHtype hHlen hChaddr hXid hCiaddr hBcast hGiaddr hCid ⊢
    have hci0 : UInt32.ofNat r.ciaddr.val = 0 := by rw [hci, hReqKind]; rfl
    have hmt : (replyToSpecMsg { r with yiaddr := yi, lease_time := some lease }).msgType =
        some Dhcp.MessageType.offer := by
      simp only [Dhcp.Message.msgType, Dhcp.Message.value, replyToSpecMsg, hkind]; rfl
    refine ⟨hReqType, rfl, by simp [replyToSpecMsg, hht, hHtype],
      by simp [replyToSpecMsg, hhw, hHlen], rfl, by simp [replyToSpecMsg, hxid, hXid], rfl,
      by simp [replyToSpecMsg, hci0], trivial, Or.inl rfl,
      by simp [replyToSpecMsg, hbc, hBcast], by simp [replyToSpecMsg, hgi, hGiaddr],
      by simp [replyToSpecMsg, hhw, hChaddr], hmt,
      ?_, ?_, ⟨UInt32.ofNat own.val, h54', hOwn⟩, ?_⟩
    · intro c
      simp only [Dhcp.serverOptionRule, Dhcp.Message.has, Dhcp.ServerSend.req, replyToSpecMsg,
        hkind, hrt, hrbt, hcid, hCid, hparams, List.find?_nil, Option.map_none]
      generalize c.toNat = n
      split
      · trivial
      · trivial
      · trivial
      · trivial
      · trivial
      · trivial
      · trivial
      · trivial
      · trivial
      · trivial
      · trivial
      · by_cases hs : (req.opts 61).isSome = true <;> simp [hs, Dhcp.Req.mustHold]
      · simp [Dhcp.Req.mustHold]
    · intro id hid
      have h61 : (61 : UInt8).toNat = 61 := rfl
      simp only [replyToSpecMsg, h61, hcid, hCid]
      exact hid
    · simp only [Dhcp.Message.durationOpt, Dhcp.Message.value, replyToSpecMsg, Option.map_some,
        Dhcp.kindOf, Dhcp.Kind.decode, Dhcp.Kind.lengthOk, DhcpEngineSend.be32Bytes]
      rfl
  | ackRequest req =>
    dsimp only [rk, Dhcp.ServerSendMust, Dhcp.ServerSend.req, Dhcp.ServerSend.reqType,
      Dhcp.ServerSend.type] at hReqType hReqKind hHtype hHlen hChaddr hXid hCiaddr hBcast hGiaddr hCid ⊢
    obtain ⟨hReqK, hReqAddr⟩ := hReqKind
    have hciEq : UInt32.ofNat r.ciaddr.val = req.ciaddr := by rw [hci, hReqK]; exact hCiaddr
    have hmt : (replyToSpecMsg { r with yiaddr := yi, lease_time := some lease }).msgType =
        some Dhcp.MessageType.ack := by
      simp only [Dhcp.Message.msgType, Dhcp.Message.value, replyToSpecMsg, hkind]; rfl
    refine ⟨hReqType, rfl, by simp [replyToSpecMsg, hht, hHtype],
      by simp [replyToSpecMsg, hhw, hHlen], rfl, by simp [replyToSpecMsg, hxid, hXid], rfl,
      Or.inl (by simp [replyToSpecMsg, hciEq]), by simp [replyToSpecMsg, hReqAddr], Or.inl rfl,
      by simp [replyToSpecMsg, hbc, hBcast], by simp [replyToSpecMsg, hgi, hGiaddr],
      by simp [replyToSpecMsg, hhw, hChaddr], hmt,
      ?_, ?_, ⟨UInt32.ofNat own.val, h54', hOwn⟩, ?_⟩
    · intro c
      simp only [Dhcp.serverOptionRule, Dhcp.Message.has, Dhcp.ServerSend.req, replyToSpecMsg,
        hkind, hrt, hrbt, hcid, hCid, hparams, List.find?_nil, Option.map_none]
      generalize c.toNat = n
      split
      · trivial
      · trivial
      · trivial
      · trivial
      · trivial
      · trivial
      · trivial
      · trivial
      · trivial
      · trivial
      · trivial
      · by_cases hs : (req.opts 61).isSome = true <;> simp [hs, Dhcp.Req.mustHold]
      · simp [Dhcp.Req.mustHold]
    · intro id hid
      have h61 : (61 : UInt8).toNat = 61 := rfl
      simp only [replyToSpecMsg, h61, hcid, hCid]
      exact hid
    · simp only [Dhcp.Message.durationOpt, Dhcp.Message.value, replyToSpecMsg, Option.map_some,
        Dhcp.kindOf, Dhcp.Kind.decode, Dhcp.Kind.lengthOk, DhcpEngineSend.be32Bytes]
      rfl

/-! ## 7. `Server.tick` satisfies `Dhcp.ServerTickStep` and `Dhcp.ServerRunOk` -/

private def expireBindingAt (now : Std.U64) (b : server.Binding) : server.Binding :=
  match b.expires with
  | some t => if t.val ≤ now.val then { b with activity := .Inactive } else b
  | none => b

private theorem find?_map_preserves_pred {α : Type _} (f : α → α) (p : α → Bool)
    (hp : ∀ x, p (f x) = p x) : ∀ l : List α,
    (l.map f).find? p = (l.find? p).map f
  | [] => rfl
  | x :: xs => by
    simp only [List.map_cons, List.find?_cons, hp x]
    cases p x <;> simp [find?_map_preserves_pred f p hp xs]

/-- `server.Server.tick` advances the clock, satisfies `Dhcp.ServerTickStep`,
`Dhcp.ServerRunOk` (for the tick step), and `Dhcp.OfferReclaimShould`
(RFC 2131 §1.6, §3.1, §4.3.2, §4.3.3). -/
theorem server_tick_run_spec
    {B : Type _} {OUT : Std.Usize}
    (selfAddr : Dhcp.IPv4 → Prop) (cfg : Dhcp.ServerConfig) (subnet : Dhcp.IPv4)
    (self : server.Server B OUT) (milliseconds : Std.U64)
    (hNow : self.now.val ≤ 2 ^ 62)
    (hMs : milliseconds.val ≤ 2 ^ 62 - self.now.val)
    (hUniqOffers : ∀ o1 ∈ self.offers.val, ∀ o2 ∈ self.offers.val,
      o1.address = o2.address → o1.key = o2.key) :
    ∃ self',
      server.Server.tick self milliseconds = ok (.Consumed, self') ∧
      self'.now.val = self.now.val + milliseconds.val ∧
      Dhcp.ServerTickStep cfg (self'.now.val / 1000) (serverDbOf subnet self) (serverDbOf subnet self') ∧
      Dhcp.ServerRunOk selfAddr cfg
        [{ now := self'.now.val / 1000, db := serverDbOf subnet self, ev := .tick, db' := serverDbOf subnet self' }] ∧
      Dhcp.OfferReclaimShould
        (fun a => ∀ o ∈ self.offers.val,
          UInt32.ofNat o.address.val = a → o.held_until.val ≤ self'.now.val)
        (serverDbOf subnet self') := by
  unfold server.Server.tick
  rcases limit_spec with ⟨lim, hLim, hLimVal⟩
  rw [hLim, bind_ok]
  have hNotGt1 : ¬ (self.now > lim) := by
    intro h; have : lim.val < self.now.val := h; omega
  simp only [hNotGt1, ↓reduceIte]
  rcases ok_of_spec (U64.sub_spec (x := lim) (y := self.now) (by omega)) with ⟨rem, hRem, hRemVal⟩
  rw [hRem, bind_ok]
  have hNotGt2 : ¬ (milliseconds > rem) := by
    intro h; have : rem.val < milliseconds.val := h; omega
  simp only [hNotGt2, ↓reduceIte]
  rcases ok_of_spec (U64.add_spec (x := self.now) (y := milliseconds) (by scalar_tac)) with
    ⟨now', hNow', hNow'Val⟩
  rw [hNow', bind_ok]
  rcases expire_bindings_loop_spec now' self.bindings.slice.val.length self.bindings.slice 0#usize
      (by simp) (by simp) with ⟨s1, hs1, hs1Len, _, hs1Post⟩
  have hCap : (alloc.vec.Vec.new server.HeldOffer).val.length + self.offers.val.length ≤ Usize.max := by
    simp [alloc.vec.Vec.new]
  let offersIter : alloc.vec.into_iter.IntoIter server.HeldOffer := self.offers
  rcases held_offers_loop_spec now' offersIter.val.length offersIter
      (alloc.vec.Vec.new server.HeldOffer) rfl hCap with ⟨v, hv, hvv⟩
  have hHeld : server.held_offers self.offers now' = ok v := by
    unfold server.held_offers
    rw [show alloc.vec.IntoIteratorVec.into_iter self.offers = ok offersIter from rfl, bind_ok]
    exact hv
  have hBody :
      ((do
        let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut self.bindings)
        let s1 ← server.expire_bindings s now'
        let (offers, _) := core.mem.replace self.offers (alloc.vec.Vec.new server.HeldOffer)
        let v ← server.held_offers offers now'
        let v1 := deref_mut_back s1
        ok (server.ServerObservation.Consumed,
          { self with now := now', bindings := v1, offers := v })) :
        Result ((server.ServerObservation B) × (server.Server B OUT))) =
      (do
        let s1 ← server.expire_bindings self.bindings.slice now'
        let v ← server.held_offers self.offers now'
        ok (server.ServerObservation.Consumed,
          { self with now := now', bindings := { slice := s1 }, offers := v })) := by
    simp only [lift, bind_ok, alloc.vec.Vec.deref_mut, core.mem.replace]
    rfl
  rw [hBody]
  unfold server.expire_bindings
  rw [hs1, bind_ok, hHeld, bind_ok]
  let self' : server.Server B OUT := { self with now := now', bindings := { slice := s1 }, offers := v }
  have hs1Map : s1.val = self.bindings.val.map (expireBindingAt now') := by
    apply List.ext_getElem?
    intro j
    by_cases hj : j < self.bindings.val.length
    · rw [List.getElem?_map, hs1Post j (Nat.zero_le j) hj]
      rfl
    · have hs1Len' : s1.val.length = self.bindings.val.length := hs1Len
      rw [List.getElem?_eq_none (by omega), List.getElem?_map, List.getElem?_eq_none (by omega)]
      rfl
  have hOffersEq : v.val = self.offers.val.filter (fun o => decide (now'.val < o.held_until.val)) := by
    simpa [alloc.vec.Vec.new] using hvv
  have hFindMap : ∀ k,
      self'.bindings.val.find? (fun b => decide (Dhcp.ClientKey.scoped subnet (serverKeyOf b.key) = k)) =
        (self.bindings.val.find? (fun b => decide (Dhcp.ClientKey.scoped subnet (serverKeyOf b.key) = k))).map
          (expireBindingAt now') := by
    intro k
    change s1.val.find? _ = _
    rw [hs1Map]
    apply find?_map_preserves_pred
    intro b
    unfold expireBindingAt
    cases b.expires with
    | none => rfl
    | some t => by_cases ht : t.val ≤ now'.val <;> simp [ht]
  have hTickStep : Dhcp.ServerTickStep cfg (self'.now.val / 1000)
      (serverDbOf subnet self) (serverDbOf subnet self') := by
    refine ⟨?_, ?_, fun _ h => h, fun _ h1 h2 => absurd h1 h2, fun _ _ => rfl, fun _ _ => rfl, ?_⟩
    · intro k bSpec hAct
      simp only [Dhcp.ServerDb.active, serverDbOf] at hAct
      cases hFind : self.bindings.val.find? (fun b => decide (Dhcp.ClientKey.scoped subnet (serverKeyOf b.key) = k)) with
      | none => simp [hFind] at hAct
      | some b =>
        simp only [hFind, Option.map_some] at hAct
        split at hAct
        · rename_i hCond
          simp only [Option.some.injEq] at hAct
          subst hAct
          simp only [Bool.and_eq_true, Bool.not_eq_true'] at hCond
          simp only [serverDbOf, hFindMap k, hFind, Option.map_some, Option.some.injEq]
          unfold expireBindingAt
          cases hExp : b.expires with
          | none => rfl
          | some t =>
            have hlt : now'.val / 1000 < t.val / 1000 := by
              have h2 := hCond.2
              simp only [serverBindingOf, hExp, Option.map_some, Dhcp.ltT, decide_eq_true_eq] at h2
              exact h2
            have hNotLe : ¬ (t.val ≤ now'.val) := by omega
            simp [hNotLe]
        · cases hAct
    · intro k hAct
      simp only [serverDbOf, hFindMap k]
      cases hFind : self.bindings.val.find? (fun b => decide (Dhcp.ClientKey.scoped subnet (serverKeyOf b.key) = k)) with
      | none => left; rfl
      | some b =>
        simp only [Option.map_some]
        unfold expireBindingAt
        cases hExp : b.expires with
        | none => left; rfl
        | some t =>
          by_cases hLe : t.val ≤ now'.val
          · simp only [hLe, ↓reduceIte]
            right; right
            refine ⟨serverBindingOf b, rfl, ?_⟩
            simp [serverBindingOf, hExp]
          · simp only [hLe, ↓reduceIte]
            left; trivial
    · intro a
      simp only [serverDbOf, offeredView]
      cases hFind' : self'.offers.val.find? (fun o => decide (UInt32.ofNat o.address.val = a)) with
      | none => right; rfl
      | some o' =>
        left
        have hMem' : o' ∈ self'.offers.val := List.mem_of_find?_eq_some hFind'
        have hAddr' : UInt32.ofNat o'.address.val = a :=
          of_decide_eq_true (List.find?_some
            (p := fun o : server.HeldOffer => decide (UInt32.ofNat o.address.val = a)) hFind')
        have hMemOrig : o' ∈ self.offers.val := by
          change o' ∈ v.val at hMem'
          rw [hOffersEq, List.mem_filter] at hMem'
          exact hMem'.1
        cases hFind : self.offers.val.find? (fun o => decide (UInt32.ofNat o.address.val = a)) with
        | none =>
          have hNone := List.find?_eq_none.mp hFind o' hMemOrig
          simp [hAddr'] at hNone
        | some o0 =>
          have hMem0 : o0 ∈ self.offers.val := List.mem_of_find?_eq_some hFind
          have hAddr0 : UInt32.ofNat o0.address.val = a :=
            of_decide_eq_true (List.find?_some
              (p := fun o : server.HeldOffer => decide (UInt32.ofNat o.address.val = a)) hFind)
          have hEqAddr : o'.address = o0.address :=
            DhcpEngineClient.ofU32_inj (hAddr'.trans hAddr0.symm)
          have hEqKey : o'.key = o0.key := hUniqOffers o' hMemOrig o0 hMem0 hEqAddr
          simp [hEqKey]
  have hReclaim : Dhcp.OfferReclaimShould
      (fun a => ∀ o ∈ self.offers.val,
        UInt32.ofNat o.address.val = a → o.held_until.val ≤ self'.now.val)
      (serverDbOf subnet self') := by
    intro a hTimedOut
    simp only [serverDbOf, offeredView]
    cases hFind : self'.offers.val.find? (fun o => decide (UInt32.ofNat o.address.val = a)) with
    | none => rfl
    | some o =>
      have hMem : o ∈ self'.offers.val := List.mem_of_find?_eq_some hFind
      have hAddr : UInt32.ofNat o.address.val = a :=
        of_decide_eq_true (List.find?_some
          (p := fun o : server.HeldOffer => decide (UInt32.ofNat o.address.val = a)) hFind)
      change o ∈ v.val at hMem
      rw [hOffersEq, List.mem_filter] at hMem
      have hLt : now'.val < o.held_until.val := of_decide_eq_true hMem.2
      have hLe : o.held_until.val ≤ now'.val := hTimedOut o hMem.1 hAddr
      omega
  refine ⟨self', rfl, hNow'Val, hTickStep, ?_, hReclaim⟩
  refine ⟨fun i hi => by simp at hi, fun i hi => by simp at hi, ?_⟩
  intro r hr
  simp only [List.mem_singleton] at hr
  subst hr
  exact hTickStep

/-! ## 8. Server helper specs (`available`, `offer_duration`, INIT-REBOOT, `ack_expiry`) -/

private theorem vec_deref_val {T : Type _} (v : alloc.vec.Vec T) :
    (alloc.vec.Vec.deref v).val = v.val := by
  simp [alloc.vec.Vec.deref]

theorem same_key_spec (a b : server.ClientKey) :
    server.receive.same_key a b = ok (decide (serverKeyOf a = serverKeyOf b)) := by
  unfold server.receive.same_key
  cases a with
  | ClientId x =>
    cases b with
    | ClientId y =>
      dsimp only
      rw [DhcpEngineClient.same_u8_spec]
      simp only [ok.injEq, decide_eq_decide, serverKeyOf, Dhcp.ClientKey.clientId.injEq,
        vec_deref_val]
      exact (DhcpEngineClient.ofBytes_eq_iff x.val y.val).symm
    | Hw _ _ => simp [serverKeyOf]
  | Hw h x =>
    cases b with
    | ClientId _ => simp [serverKeyOf]
    | Hw g y =>
      dsimp only
      rw [DhcpEngineClient.same_u8_spec, bind_ok]
      simp only [ok.injEq, serverKeyOf, Dhcp.ClientKey.hw.injEq, vec_deref_val]
      by_cases hhg : h = g
      · subst hhg
        simp only [decide_true, Bool.true_and, true_and, decide_eq_decide]
        exact (DhcpEngineClient.ofBytes_eq_iff x.val y.val).symm
      · have hne : (⟨h.bv⟩ : UInt8) ≠ (⟨g.bv⟩ : UInt8) := fun he => hhg (DhcpEngineClient.ofU8_inj he)
        simp [hhg, hne]

private theorem contains_loop_spec (list : Slice Std.U32) (x : Std.U32) :
    ∀ k (i : Std.Usize), i.val ≤ list.val.length → list.val.length - i.val = k →
      contains_loop list x i = ok (decide (x ∈ list.val.drop i.val)) := by
  intro k
  induction k with
  | zero =>
    intro i hi hk
    rw [contains_loop.eq_def]
    have hnlt : ¬ (i < Slice.len list) := fun h => by
      have : i.val < list.val.length := h; omega
    simp only [hnlt, ↓reduceIte, List.drop_eq_nil_of_le (by omega : list.val.length ≤ i.val),
      List.not_mem_nil, decide_false]
  | succ k ih =>
    intro i hi hk
    have hlt : i.val < list.val.length := by omega
    have hltU : i < Slice.len list := hlt
    rw [contains_loop.eq_def]
    simp only [hltU, ↓reduceIte]
    rcases ok_of_spec (Slice.index_usize_spec list i hlt) with ⟨v, hv, hvv⟩
    rw [hv, bind_ok]
    have hdrop : list.val.drop i.val = v :: list.val.drop (i.val + 1) := by
      rw [hvv]; exact List.drop_eq_getElem_cons hlt
    rw [hdrop]
    by_cases heq : v = x
    · subst heq
      simp
    · simp only [heq, ↓reduceIte]
      have hBound : list.val.length ≤ Usize.max := list.property
      rcases ok_of_spec (Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac)) with ⟨i2, hi2, hi2v⟩
      rw [hi2, bind_ok, ih i2 (by have : (1#usize).val = 1 := rfl; omega)
        (by have : (1#usize).val = 1 := rfl; omega)]
      have hi2Eq : i2.val = i.val + 1 := by simpa using hi2v
      rw [hi2Eq]
      simp [Ne.symm heq]

theorem contains_spec (list : Slice Std.U32) (x : Std.U32) :
    contains list x = ok (decide (x ∈ list.val)) := by
  simpa using contains_loop_spec list x list.val.length 0#usize (Nat.zero_le _) (Nat.sub_zero _)

private theorem bound_elsewhere_loop_spec (bindings : Slice server.Binding)
    (key : server.ClientKey) (addr : Std.U32) :
    ∀ k (i : Std.Usize), i.val ≤ bindings.val.length → bindings.val.length - i.val = k →
      ∃ b, server.receive.bound_elsewhere_loop bindings key addr i = ok b ∧
        (b = false → ∀ x ∈ bindings.val.drop i.val,
          x.activity = .Active → x.address = addr → serverKeyOf x.key = serverKeyOf key) := by
  intro k
  induction k with
  | zero =>
    intro i hi hk
    rw [server.receive.bound_elsewhere_loop.eq_def]
    have hnlt : ¬ (i < Slice.len bindings) := fun h => by
      have : i.val < bindings.val.length := h; omega
    simp only [hnlt, ↓reduceIte]
    exact ⟨false, rfl, fun _ x hx => by
      rw [List.drop_eq_nil_of_le (by omega)] at hx; cases hx⟩
  | succ k ih =>
    intro i hi hk
    have hlt : i.val < bindings.val.length := by omega
    have hltU : i < Slice.len bindings := hlt
    rw [server.receive.bound_elsewhere_loop.eq_def]
    simp only [hltU, ↓reduceIte]
    rcases ok_of_spec (Slice.index_usize_spec bindings i hlt) with ⟨x, hx, hxv⟩
    rw [hx, bind_ok]
    have hdrop : bindings.val.drop i.val = x :: bindings.val.drop (i.val + 1) := by
      rw [hxv]; exact List.drop_eq_getElem_cons hlt
    have hbto : ∃ b1, server.receive.bound_to_other x key addr = ok b1 ∧
        (b1 = false → x.activity = .Active → x.address = addr → serverKeyOf x.key = serverKeyOf key) := by
      unfold server.receive.bound_to_other
      cases hact : x.activity with
      | Inactive => exact ⟨false, rfl, fun _ h => by cases h⟩
      | Active =>
        by_cases haddr : x.address = addr
        · have hbne : (x.address != addr) = false := by simp [haddr]
          simp only [hbne, Bool.false_eq_true, ↓reduceIte, same_key_spec, bind_ok]
          refine ⟨!decide (serverKeyOf x.key = serverKeyOf key), rfl, ?_⟩
          intro hnot _ _
          simp only [Bool.not_eq_false', decide_eq_true_eq] at hnot
          exact hnot
        · have hbne : (x.address != addr) = true := by simp [haddr]
          simp only [hbne, ↓reduceIte]
          exact ⟨false, rfl, fun _ _ heq => absurd heq haddr⟩
    rcases hbto with ⟨b1, hb1, hb1Imp⟩
    rw [hb1, bind_ok]
    cases b1 with
    | true => exact ⟨true, rfl, fun h => by cases h⟩
    | false =>
      have hBound : bindings.val.length ≤ Usize.max := bindings.property
      rcases ok_of_spec (Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac)) with ⟨i2, hi2, hi2v⟩
      rw [hi2, bind_ok]
      have hi2Eq : i2.val = i.val + 1 := by simpa using hi2v
      rcases ih i2 (by omega) (by omega) with ⟨b, hb, hbImp⟩
      refine ⟨b, hb, fun hbf y hy hact haddr => ?_⟩
      rw [hdrop, List.mem_cons] at hy
      rcases hy with rfl | hy'
      · exact hb1Imp rfl hact haddr
      · exact hbImp hbf y (by rw [← hi2Eq] at hy'; exact hy') hact haddr

/-- If `server.receive.Server.available` returns `ok true`, then `(serverDbOf subnet self)`
satisfies `Dhcp.ServerDb.mayGive` for `.scoped subnet (serverKeyOf key)` and `addr`
(RFC 2131 §1.6, §4.3.3). -/
theorem server_available_mayGive_spec
    {B : Type _} {OUT : Std.Usize}
    (subnet : Dhcp.IPv4) (self : server.Server B OUT) (key : server.ClientKey) (addr : Std.U32)
    (hAvail : server.receive.Server.available self key addr = ok true) :
    (serverDbOf subnet self).mayGive (self.now.val / 1000)
      (Dhcp.ClientKey.scoped subnet (serverKeyOf key)) (UInt32.ofNat addr.val) := by
  unfold server.receive.Server.available at hAvail
  dsimp only at hAvail
  rw [contains_spec, bind_ok] at hAvail
  by_cases hunav : addr ∈ (alloc.vec.Vec.deref self.unavailable).val
  · simp [hunav] at hAvail
  · simp only [hunav, decide_false, Bool.false_eq_true, ↓reduceIte] at hAvail
    rcases bound_elsewhere_loop_spec (alloc.vec.Vec.deref self.bindings) key addr
      (alloc.vec.Vec.deref self.bindings).val.length
      0#usize (Nat.zero_le _) (Nat.sub_zero _) with ⟨b1, hb1, hb1Imp⟩
    change (do let b1 ← server.receive.bound_elsewhere_loop (alloc.vec.Vec.deref self.bindings) key addr 0#usize; _) = _ at hAvail
    simp only [hb1] at hAvail
    cases b1 with
    | true => simp at hAvail
    | false =>
      constructor
      · intro ⟨u, huMem, huEq⟩
        have hEq : u = addr := DhcpEngineClient.ofU32_inj huEq
        subst hEq
        exact hunav (by simpa [alloc.vec.Vec.deref] using huMem)
      · intro k' hkNe bSpec hAct hAddrEq
        simp only [Dhcp.ServerDb.active, serverDbOf] at hAct
        cases hFind : self.bindings.val.find? (fun b => decide (Dhcp.ClientKey.scoped subnet (serverKeyOf b.key) = k')) with
        | none => simp [hFind] at hAct
        | some b =>
          simp only [hFind, Option.map_some] at hAct
          split at hAct
          · rename_i hCond
            simp only [Option.some.injEq] at hAct
            subst hAct
            simp only [Bool.and_eq_true, Bool.not_eq_true', serverBindingOf] at hCond
            have hActB : b.activity = .Active := by
              cases hA : b.activity with
              | Active => rfl
              | Inactive => simp [hA] at hCond
            have hMemB : b ∈ self.bindings.val := List.mem_of_find?_eq_some hFind
            have hKeyB : Dhcp.ClientKey.scoped subnet (serverKeyOf b.key) = k' :=
              of_decide_eq_true (List.find?_some
                (p := fun b : server.Binding => decide (Dhcp.ClientKey.scoped subnet (serverKeyOf b.key) = k')) hFind)
            have hAddrB : b.address = addr := DhcpEngineClient.ofU32_inj hAddrEq
            have hSame := hb1Imp rfl b (by simpa [alloc.vec.Vec.deref] using hMemB) hActB hAddrB
            exact hkNe (hKeyB.symm.trans (congrArg (Dhcp.ClientKey.scoped subnet) hSame))
          · cases hAct

private theorem binding_for_loop_spec (bindings : Slice server.Binding) (key : server.ClientKey) :
    ∀ k (i : Std.Usize), i.val ≤ bindings.val.length → bindings.val.length - i.val = k →
      ∃ o, server.receive.binding_for_loop bindings key i = ok o ∧
        match o with
        | none => (bindings.val.drop i.val).find? (fun b => decide (serverKeyOf b.key = serverKeyOf key)) = none
        | some j => ∃ hj : j.val < bindings.val.length,
            (bindings.val.drop i.val).find? (fun b => decide (serverKeyOf b.key = serverKeyOf key)) =
              some (bindings.val[j.val]'hj) := by
  intro k
  induction k with
  | zero =>
    intro i hi hk
    rw [server.receive.binding_for_loop.eq_def]
    have hnlt : ¬ (i < Slice.len bindings) := fun h => by
      have : i.val < bindings.val.length := h; omega
    simp only [hnlt, ↓reduceIte]
    exact ⟨none, rfl, by rw [List.drop_eq_nil_of_le (by omega)]; rfl⟩
  | succ k ih =>
    intro i hi hk
    have hlt : i.val < bindings.val.length := by omega
    have hltU : i < Slice.len bindings := hlt
    rw [server.receive.binding_for_loop.eq_def]
    simp only [hltU, ↓reduceIte]
    rcases ok_of_spec (Slice.index_usize_spec bindings i hlt) with ⟨b, hb, hbv⟩
    rw [hb, bind_ok, same_key_spec, bind_ok]
    have hdrop : bindings.val.drop i.val = b :: bindings.val.drop (i.val + 1) := by
      rw [hbv]; exact List.drop_eq_getElem_cons hlt
    rw [hdrop, List.find?_cons]
    by_cases hmatch : serverKeyOf b.key = serverKeyOf key
    · simp only [hmatch, decide_true, ↓reduceIte]
      exact ⟨some i, rfl, hlt, by rw [hbv]⟩
    · simp only [hmatch, decide_false, Bool.false_eq_true, ↓reduceIte]
      have hBound : bindings.val.length ≤ Usize.max := bindings.property
      rcases ok_of_spec (Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac)) with ⟨i2, hi2, hi2v⟩
      rw [hi2, bind_ok]
      have hi2Eq : i2.val = i.val + 1 := by simpa using hi2v
      rcases ih i2 (by omega) (by omega) with ⟨o, ho, hpost⟩
      rw [hi2Eq] at hpost
      exact ⟨o, ho, hpost⟩

theorem binding_for_spec (bindings : Slice server.Binding) (key : server.ClientKey) :
    ∃ o, server.receive.binding_for bindings key = ok o ∧
      match o with
      | none => bindings.val.find? (fun b => decide (serverKeyOf b.key = serverKeyOf key)) = none
      | some j => ∃ hj : j.val < bindings.val.length,
          bindings.val.find? (fun b => decide (serverKeyOf b.key = serverKeyOf key)) =
            some (bindings.val[j.val]'hj) := by
  simpa using binding_for_loop_spec bindings key bindings.val.length 0#usize
    (Nat.zero_le _) (Nat.sub_zero _)

private theorem authorized_loop_spec (cfg : server.ServerConfig) (idx : Std.Usize) :
    ∀ k (i : Std.Usize), i.val ≤ cfg.renewal_authority.val.length →
      cfg.renewal_authority.val.length - i.val = k →
      server.receive.authorized_loop cfg idx i = ok (decide (idx ∈ cfg.renewal_authority.val.drop i.val)) := by
  intro k
  induction k with
  | zero =>
    intro i hi hk
    rw [server.receive.authorized_loop.eq_def]
    have hnlt : ¬ (i < alloc.vec.Vec.len cfg.renewal_authority) := fun h => by
      have : i.val < cfg.renewal_authority.val.length := by simpa [alloc.vec.Vec.len] using h
      omega
    simp only [hnlt, ↓reduceIte, List.drop_eq_nil_of_le (by omega : cfg.renewal_authority.val.length ≤ i.val),
      List.not_mem_nil, decide_false]
  | succ k ih =>
    intro i hi hk
    have hlt : i.val < cfg.renewal_authority.val.length := by omega
    have hltU : i < alloc.vec.Vec.len cfg.renewal_authority := by
      simpa [alloc.vec.Vec.len] using hlt
    rw [server.receive.authorized_loop.eq_def]
    simp only [hltU, ↓reduceIte]
    rcases ok_of_spec (Slice.index_usize_spec cfg.renewal_authority.slice i hlt) with ⟨v, hv, hvv⟩
    have hvi : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        cfg.renewal_authority i = ok v := by
      unfold alloc.vec.Vec.index; simpa [core.slice.index.Slice.index] using hv
    rw [hvi, bind_ok]
    have hdrop : cfg.renewal_authority.val.drop i.val = v :: cfg.renewal_authority.val.drop (i.val + 1) := by
      rw [hvv]; exact List.drop_eq_getElem_cons hlt
    rw [hdrop]
    by_cases heq : v = idx
    · subst heq; simp
    · simp only [heq, ↓reduceIte]
      have hBound : cfg.renewal_authority.val.length ≤ Usize.max := cfg.renewal_authority.property
      rcases ok_of_spec (Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac)) with ⟨i2, hi2, hi2v⟩
      rw [hi2, bind_ok, ih i2 (by have : (1#usize).val = 1 := rfl; omega)
        (by have : (1#usize).val = 1 := rfl; omega)]
      have hi2Eq : i2.val = i.val + 1 := by simpa using hi2v
      rw [hi2Eq]
      simp [Ne.symm heq]

theorem authorized_spec (cfg : server.ServerConfig) (idx : Std.Usize) :
    server.receive.authorized cfg idx = ok (decide (idx ∈ cfg.renewal_authority.val)) := by
  simpa using authorized_loop_spec cfg idx cfg.renewal_authority.val.length 0#usize
    (Nat.zero_le _) (Nat.sub_zero _)

private theorem remaining_spec (now : Std.U64) (expires : Option Std.U64) :
    ∃ d, server.receive.remaining now expires = ok d ∧
      Dhcp.durLe (toSpecDuration d) (Dhcp.relTo (now.val / 1000) (expires.map (fun t => t.val / 1000))) = true ∧
      (∀ t, expires = some t → t.val / 1000 ≤ now.val / 1000 → d = .Seconds 0#u32) := by
  unfold server.receive.remaining
  cases expires with
  | none =>
    exact ⟨.Infinity, rfl, rfl, fun _ h => by cases h⟩
  | some t =>
    by_cases hgt : now.val < t.val
    · have hgtU : t > now := hgt
      simp only [hgtU, ↓reduceIte]
      rcases ok_of_spec (U64.sub_spec (x := t) (y := now) (by omega)) with ⟨left, hleft, hleftv⟩
      rcases ok_of_spec (U64.div_spec (x := left) (y := 1000#u64) (by decide)) with ⟨q, hq, hqv⟩
      simp only [hleft, hq, lift, bind_ok]
      have h1000 : (1000#u64).val = 1000 := rfl
      have hqEq : q.val = (t.val - now.val) / 1000 := by rw [hqv, hleftv.1, h1000]
      let r : Std.U32 := UScalar.cast .U32 q
      have hrLe : r.val ≤ (t.val - now.val) / 1000 := by
        rw [UScalar.cast_val_eq, hqEq]; exact Nat.mod_le _ _
      refine ⟨.Seconds r, rfl, ?_, ?_⟩
      · simp only [toSpecDuration, Option.map_some, Dhcp.relTo, Dhcp.durLe, decide_eq_true_eq]
        omega
      · intro t' ht' hle
        cases ht'
        have hq0 : q.val = 0 := by omega
        have hr0 : r = 0#u32 := UScalar.eq_of_val_eq (by rw [UScalar.cast_val_eq, hq0]; rfl)
        rw [hr0]
    · have hgtU : ¬ (t > now) := hgt
      simp only [hgtU, ↓reduceIte, bind_ok]
      rcases ok_of_spec (U64.div_spec (x := 0#u64) (y := 1000#u64) (by decide)) with ⟨q, hq, hqv⟩
      simp only [hq, lift, bind_ok]
      have hq0 : q.val = 0 := by simpa using hqv
      have hr0 : (UScalar.cast .U32 q : Std.U32) = 0#u32 :=
        UScalar.eq_of_val_eq (by rw [UScalar.cast_val_eq, hq0]; rfl)
      rw [hr0]
      exact ⟨.Seconds 0#u32, rfl, by simp [toSpecDuration, Dhcp.relTo, Dhcp.durLe], fun _ _ _ => rfl⟩

private theorem durLe_refl (d : Dhcp.Duration) : Dhcp.durLe d d = true := by
  cases d <;> simp [Dhcp.durLe]

private theorem configured_duration_nil (table : Slice (server.ClientKey × Duration))
    (key : server.ClientKey) (hNil : table.val = []) :
    server.receive.configured_duration table key = ok none := by
  unfold server.receive.configured_duration
  rw [server.receive.configured_duration_loop.eq_def]
  have hnlt : ¬ (0#usize < Slice.len table) := by
    intro h
    have h1 : (0#usize).val < (Slice.len table).val := (UScalar.lt_equiv _ _).1 h
    have h2 : (Slice.len table).val = table.val.length := by simp [Slice.len]
    rw [h2, hNil] at h1
    simp at h1
  simp [hnlt]

private theorem policy_duration_default (config : server.ServerConfig)
    (key : server.ClientKey) (pool : server.Pool)
    (hNil : config.client_lease_durations.val = []) :
    server.receive.policy_duration config key none pool = ok pool.default_lease := by
  unfold server.receive.policy_duration
  dsimp only
  rw [configured_duration_nil (alloc.vec.Vec.deref config.client_lease_durations) key
    (by simpa [alloc.vec.Vec.deref] using hNil), bind_ok]

private theorem policy_duration_ok (config : server.ServerConfig)
    (key : server.ClientKey) (leaseTime : Option Duration) (pool : server.Pool)
    (hNil : config.client_lease_durations.val = []) :
    ∃ d, server.receive.policy_duration config key leaseTime pool = ok d := by
  unfold server.receive.policy_duration
  dsimp only
  rw [configured_duration_nil (alloc.vec.Vec.deref config.client_lease_durations) key
    (by simpa [alloc.vec.Vec.deref] using hNil), bind_ok]
  cases leaseTime with
  | none => exact ⟨pool.default_lease, rfl⟩
  | some w =>
    cases config.lease_requests with
    | Ignored => exact ⟨pool.default_lease, rfl⟩
    | Honored =>
      cases w with
      | Infinity =>
        simp only [server.receive.zero_seconds, bind_ok, Bool.false_eq_true, ↓reduceIte]
        cases pool.maximum_lease <;> exact ⟨_, by simp [dur_le]; rfl⟩
      | Seconds n =>
        simp only [server.receive.zero_seconds, bind_ok]
        by_cases h0 : n = 0#u32
        · simp [h0]
        · simp only [h0, decide_false, Bool.false_eq_true, ↓reduceIte]
          cases pool.maximum_lease with
          | Infinity => exact ⟨_, by simp [dur_le]; rfl⟩
          | Seconds m =>
            by_cases hle : n ≤ m <;> exact ⟨_, by simp [dur_le, hle]; rfl⟩

private theorem find_scoped_eq (subnet : Dhcp.IPv4) (key : server.ClientKey)
    (bs : List server.Binding) :
    bs.find? (fun b => decide (Dhcp.ClientKey.scoped subnet (serverKeyOf b.key) =
      Dhcp.ClientKey.scoped subnet (serverKeyOf key))) =
    bs.find? (fun b => decide (serverKeyOf b.key = serverKeyOf key)) := by
  congr 1; funext b; simp

/-- `server.receive.Server.offer_duration` always succeeds for a valid pool index
and produces a duration satisfying `Dhcp.OfferLeaseMust` (RFC 2131 §3.3, §4.3.1). -/
theorem server_offer_duration_spec
    {B : Type _} {OUT : Std.Usize}
    (cfg : Dhcp.ServerConfig) (rxIface : Dhcp.IPv4) (req : Dhcp.Message)
    (self : server.Server B OUT) (index : Std.Usize) (key : server.ClientKey)
    (leaseTime : Option Duration) (pool : server.Pool)
    (hPoolIdx : index.val < self.config.pools.val.length)
    (hPoolEq : self.config.pools.val[index.val]'hPoolIdx = pool)
    (hNoOverride : self.config.client_lease_durations.val = [])
    (hDefault : toSpecDuration pool.default_lease = cfg.defaultLease)
    (hKey : req.key = serverKeyOf key)
    (hReqLease : leaseTime.map toSpecDuration = req.durationOpt 51) :
    ∃ d,
      server.receive.Server.offer_duration self index key leaseTime = ok d ∧
      ∀ m : Dhcp.Message,
        m.durationOpt 51 = some (toSpecDuration d) →
        Dhcp.OfferLeaseMust cfg (serverDbOf (cfg.subnetOf (Dhcp.netOf req rxIface)) self)
          (self.now.val / 1000) rxIface req m := by
  unfold server.receive.Server.offer_duration
  have hNotGe : ¬ (index ≥ alloc.vec.Vec.len self.config.pools) := by
    intro h
    have : self.config.pools.val.length ≤ index.val := by simpa [alloc.vec.Vec.len] using h
    omega
  simp only [hNotGe, ↓reduceIte]
  rcases ok_of_spec (Slice.index_usize_spec self.config.pools.slice index hPoolIdx) with ⟨p, hp, hpv⟩
  have hpi : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice server.Pool)
      self.config.pools index = ok pool := by
    unfold alloc.vec.Vec.index
    rw [show p = pool from hpv.trans hPoolEq] at hp
    simpa [core.slice.index.Slice.index] using hp
  rw [hpi, bind_ok]
  cases leaseTime with
  | some w =>
    rcases policy_duration_ok self.config key (some w) pool hNoOverride with ⟨d, hd⟩
    refine ⟨d, hd, fun m hm => ⟨toSpecDuration d, hm, fun hNone => ?_⟩⟩
    rw [← hReqLease] at hNone
    cases hNone
  | none =>
    rcases binding_for_spec (alloc.vec.Vec.deref self.bindings) key with ⟨o, ho, hpost⟩
    rw [ho, bind_ok]
    have hDerefVal : (alloc.vec.Vec.deref self.bindings).val = self.bindings.val := by
      simp [alloc.vec.Vec.deref]
    have hCfgKey : cfg.key req rxIface =
        Dhcp.ClientKey.scoped (cfg.subnetOf (Dhcp.netOf req rxIface)) (serverKeyOf key) := by
      simp [Dhcp.ServerConfig.key, hKey]
    cases o with
    | none =>
      rw [hDerefVal] at hpost
      rw [policy_duration_default self.config key pool hNoOverride]
      refine ⟨pool.default_lease, rfl, fun m hm => ⟨toSpecDuration pool.default_lease, hm, fun _ => ?_⟩⟩
      simp only [Dhcp.ServerDb.active, serverDbOf, hCfgKey, find_scoped_eq, hpost, Option.map_none]
      rw [hDefault]
      exact durLe_refl cfg.defaultLease
    | some j =>
      rcases hpost with ⟨hj, hFind⟩
      have hj' : j.val < self.bindings.slice.val.length := by rw [vec_deref_val] at hj; exact hj
      rcases ok_of_spec (Slice.index_usize_spec self.bindings.slice j hj') with ⟨b, hb, hbv⟩
      have hbl : server.receive.Server.binding_life self j = ok (b.activity, b.expires) := by
        unfold server.receive.Server.binding_life alloc.vec.Vec.index
        simp only [hb, bind_ok]
      dsimp only
      rw [hbl, bind_ok]
      have hFind' : self.bindings.val.find? (fun b => decide (serverKeyOf b.key = serverKeyOf key)) = some b := by
        simp only [vec_deref_val] at hFind
        rw [hFind]
        exact congrArg some hbv.symm
      cases hAct : b.activity with
      | Inactive =>
        rw [policy_duration_default self.config key pool hNoOverride]
        refine ⟨pool.default_lease, rfl, fun m hm => ⟨toSpecDuration pool.default_lease, hm, fun _ => ?_⟩⟩
        simp only [Dhcp.ServerDb.active, serverDbOf, hCfgKey, find_scoped_eq, hFind',
          Option.map_some, serverBindingOf, hAct, Bool.not_true, Bool.false_and,
          Bool.false_eq_true, ↓reduceIte]
        rw [hDefault]
        exact durLe_refl cfg.defaultLease
      | Active =>
        rcases remaining_spec self.now b.expires with ⟨d, hd, hdurLe, hZero⟩
        refine ⟨d, hd, fun m hm => ⟨toSpecDuration d, hm, fun _ => ?_⟩⟩
        simp only [Dhcp.ServerDb.active, serverDbOf, hCfgKey, find_scoped_eq, hFind',
          Option.map_some, serverBindingOf, hAct, Bool.not_false, Bool.true_and]
        cases hLt : Dhcp.ltT (some (self.now.val / 1000)) (b.expires.map (fun t => t.val / 1000)) with
        | true =>
          simp only [↓reduceIte]
          exact hdurLe
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          cases hExp : b.expires with
          | none => simp [hExp, Dhcp.ltT] at hLt
          | some t =>
            simp only [hExp, Option.map_some, Dhcp.ltT, decide_eq_false_iff_not, Nat.not_lt] at hLt
            have hd0 := hZero t hExp hLt
            rw [hd0]
            cases cfg.defaultLease <;> simp [toSpecDuration, Dhcp.durLe]

/-- RFC 2131 §4.3.2 INIT-REBOOT rules in `server.receive.Server`:
* when the requested address is on-subnet and the server has no binding record
  for the client, BOTH `may_acknowledge` and `should_nak` return `ok false`
  (mandatory silence);
* when the requested address is off-subnet, `may_acknowledge` returns `ok false`
  and `should_nak` returns `ok true`. -/
theorem server_init_reboot_spec
    {B : Type _} {OUT : Std.Usize}
    (cfg : Dhcp.ServerConfig) (subnet : Dhcp.IPv4)
    (self : server.Server B OUT) (index : Std.Usize) (pool : server.Pool)
    (key : server.ClientKey) (addr : Std.U32)
    (hPoolIdx : index.val < self.config.pools.val.length)
    (hPoolEq : self.config.pools.val[index.val]'hPoolIdx = pool)
    (hMask : ∀ a : Dhcp.IPv4, cfg.subnetOf a = a &&& UInt32.ofNat pool.mask.val) :
    (cfg.onSubnet (UInt32.ofNat pool.network.val) (UInt32.ofNat addr.val) →
      (serverDbOf subnet self).binding (Dhcp.ClientKey.scoped subnet (serverKeyOf key)) = none →
      server.receive.Server.may_acknowledge self key (some (.Rebooting addr)) index = ok false ∧
      server.receive.Server.should_nak self key (some (.Rebooting addr)) index = ok false) ∧
    (¬ cfg.onSubnet (UInt32.ofNat pool.network.val) (UInt32.ofNat addr.val) →
      server.receive.Server.may_acknowledge self key (some (.Rebooting addr)) index = ok false ∧
      server.receive.Server.should_nak self key (some (.Rebooting addr)) index = ok true) := by
  have hNotGe : ¬ (index ≥ alloc.vec.Vec.len self.config.pools) := by
    intro h
    have : self.config.pools.val.length ≤ index.val := by simpa [alloc.vec.Vec.len] using h
    omega
  rcases ok_of_spec (Slice.index_usize_spec self.config.pools.slice index hPoolIdx) with ⟨p, hp, hpv⟩
  have hpi : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice server.Pool)
      self.config.pools index = ok pool := by
    unfold alloc.vec.Vec.index
    rw [show p = pool from hpv.trans hPoolEq] at hp
    simpa [core.slice.index.Slice.index] using hp
  constructor
  · intro hOn hNone
    have hOnOk : server.receive.on_subnet pool addr = ok true :=
      (on_subnet_iff_spec cfg pool addr hMask).2 hOn
    rcases binding_for_spec (alloc.vec.Vec.deref self.bindings) key with ⟨o, ho, hpost⟩
    have hoNone : o = none := by
      cases o with
      | none => rfl
      | some j =>
        rcases hpost with ⟨hj, hFind⟩
        have hFind' : ∃ b, self.bindings.val.find? (fun b => decide (serverKeyOf b.key = serverKeyOf key)) = some b :=
          ⟨_, by simpa [alloc.vec.Vec.deref] using hFind⟩
        rcases hFind' with ⟨b, hbFind⟩
        change Option.map serverBindingOf
          (self.bindings.val.find? (fun b =>
            decide (Dhcp.ClientKey.scoped subnet (serverKeyOf b.key) =
              Dhcp.ClientKey.scoped subnet (serverKeyOf key)))) = none at hNone
        rw [find_scoped_eq, hbFind] at hNone
        cases hNone
    subst hoNone
    constructor
    · unfold server.receive.Server.may_acknowledge server.receive.Server.may_reboot
      simp only [hNotGe, ↓reduceIte, hpi, bind_ok, hOnOk]
      rw [ho, bind_ok]
    · unfold server.receive.Server.should_nak server.receive.Server.reboot_nak
      simp only [hNotGe, ↓reduceIte, hpi, bind_ok, hOnOk]
      rw [ho, bind_ok]
  · intro hOff
    have hOnFalse : server.receive.on_subnet pool addr = ok false := by
      rw [on_subnet_spec]
      congr 1
      apply decide_eq_false
      intro heq
      apply hOff
      simp only [Dhcp.ServerConfig.onSubnet, hMask]
      exact heq.symm
    constructor
    · unfold server.receive.Server.may_acknowledge server.receive.Server.may_reboot
      simp only [hNotGe, ↓reduceIte, hpi, bind_ok, hOnFalse, Bool.false_eq_true]
    · unfold server.receive.Server.should_nak server.receive.Server.reboot_nak
      simp only [hNotGe, ↓reduceIte, hpi, bind_ok, hOnFalse, Bool.false_eq_true]

/-- RFC 2131 §4.3.2 non-authoritative renewal: when `index` is not in
`renewal_authority` and the client has an existing binding `bSpec` in
`serverDbOf subnet self`, `server.receive.Server.ack_expiry` preserves that binding's
expiry rather than extending it. -/
theorem server_ack_expiry_spec
    {B : Type _} {OUT : Std.Usize}
    (subnet : Dhcp.IPv4) (self : server.Server B OUT) (index : Std.Usize) (key : server.ClientKey)
    (addr : Std.U32) (committed : Duration) (bSpec : Dhcp.Binding)
    (hNoAuth : index ∉ self.config.renewal_authority.val)
    (hBound : (serverDbOf subnet self).binding (Dhcp.ClientKey.scoped subnet (serverKeyOf key)) = some bSpec) :
    ∃ exp,
      server.receive.Server.ack_expiry self index key (some (.Extending addr)) committed = ok exp ∧
      exp.map (fun t => t.val / 1000) = bSpec.expiry := by
  unfold server.receive.Server.ack_expiry server.receive.keeps_expiry
  rw [authorized_spec, bind_ok]
  simp only [hNoAuth, decide_false, Bool.false_eq_true, not_false_eq_true, decide_true,
    ↓reduceIte, bind_ok]
  rcases binding_for_spec (alloc.vec.Vec.deref self.bindings) key with ⟨o, ho, hpost⟩
  rw [ho, bind_ok]
  cases o with
  | none =>
    have hNone : self.bindings.val.find? (fun b => decide (serverKeyOf b.key = serverKeyOf key)) = none := by
      simpa [alloc.vec.Vec.deref] using hpost
    change Option.map serverBindingOf
      (self.bindings.val.find? (fun b =>
        decide (Dhcp.ClientKey.scoped subnet (serverKeyOf b.key) =
          Dhcp.ClientKey.scoped subnet (serverKeyOf key)))) = some bSpec at hBound
    rw [find_scoped_eq, hNone] at hBound
    cases hBound
  | some j =>
    rcases hpost with ⟨hj, hFind⟩
    have hj' : j.val < self.bindings.slice.val.length := by rw [vec_deref_val] at hj; exact hj
    rcases ok_of_spec (Slice.index_usize_spec self.bindings.slice j hj') with ⟨b, hb, hbv⟩
    have hbl : server.receive.Server.binding_life self j = ok (b.activity, b.expires) := by
      unfold server.receive.Server.binding_life alloc.vec.Vec.index
      simp only [hb, bind_ok]
    dsimp only
    rw [hbl, bind_ok]
    have hFind' : self.bindings.val.find? (fun b => decide (serverKeyOf b.key = serverKeyOf key)) = some b := by
      simp only [vec_deref_val] at hFind
      rw [hFind]
      exact congrArg some hbv.symm
    change Option.map serverBindingOf
      (self.bindings.val.find? (fun b =>
        decide (Dhcp.ClientKey.scoped subnet (serverKeyOf b.key) =
          Dhcp.ClientKey.scoped subnet (serverKeyOf key)))) = some bSpec at hBound
    rw [find_scoped_eq, hFind', Option.map_some, Option.some.injEq] at hBound
    subst hBound
    exact ⟨b.expires, rfl, rfl⟩

end DhcpEngineServer
