import DhcpServerParameters
import DhcpServerAvailable

/-! # The frame of a reply and its route

For the translated `engines/dhcp/src/server/reply.rs`:

* `Copies q m`: the Rust `Request` `q` holds the fields of the spec
  message `m` that a reply copies and routes by (its type, 'htype',
  'chaddr', 'xid', the BROADCAST bit, 'ciaddr', 'giaddr' and option 61).
  `Server::receive` reads `q` from the received message once.
* `reply_base_spec`: `reply_base` is `replyBase` (RFC 2131 Table 3 and
  sections 3.4 and 4.3.5, RFC 6842 section 3), field by field, under the
  configuration the Rust one stands for.
* `reply_destination_spec`: the destination `reply_destination` returns
  meets `ReplyRoute` (RFC 2131 sections 3.4, 4.1, 4.3.2 and 4.3.5): it is
  `serverDestination`, or the limited broadcast exactly when the reply
  would go to a hardware address the lower layer cannot reach without
  ARP. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp
open TableProofs (ok_of_spec)
open DhcpClient (w8 w32 octs)

namespace DhcpServer

/-- The Rust request `q` holds the fields of `m` a reply copies or routes
by. -/
structure Copies (q : server.reply.Request) (m : DhcpEngineSpec.Message) : Prop where
  kind : m.msgType = DhcpDecode.typeOf q.kind
  htype : m.htype = w8 q.htype
  hwAddr : m.hwAddr = octs q.hw_addr
  xid : m.xid = w32 q.xid
  broadcast : m.broadcast = q.broadcast
  ciaddr : m.ciaddr = w32 q.ciaddr
  giaddr : m.giaddr = w32 q.giaddr
  clientId : m.clientId = q.client_id.map octs

theorem bytes_clone (v : alloc.vec.Vec U8) :
    alloc.vec.CloneVec.clone core.clone.CloneU8 v = ok v :=
  vec_clone _ (fun _ => rfl) v

/-- The message option of a reply: "NAK" in a NAK, "OK" otherwise. -/
theorem diagnostic_spec (kind : server.ReplyType) :
    ∃ v, server.reply.diagnostic kind = ok v ∧
      octs v = (if replyType kind == .nak then [78, 65, 75] else [79, 75]) := by
  have h0 : (alloc.vec.Vec.new U8).val = [] := rfl
  obtain ⟨o1, ho1, ho1v⟩ := ok_of_spec (alloc.vec.Vec.push_spec (alloc.vec.Vec.new U8) 79#u8
    (by rw [h0]; scalar_tac))
  obtain ⟨o2, ho2, ho2v⟩ := ok_of_spec (alloc.vec.Vec.push_spec o1 75#u8
    (by rw [ho1v, h0]; scalar_tac))
  obtain ⟨n1, hn1, hn1v⟩ := ok_of_spec (alloc.vec.Vec.push_spec (alloc.vec.Vec.new U8) 78#u8
    (by rw [h0]; scalar_tac))
  obtain ⟨n2, hn2, hn2v⟩ := ok_of_spec (alloc.vec.Vec.push_spec n1 65#u8
    (by rw [hn1v, h0]; scalar_tac))
  obtain ⟨n3, hn3, hn3v⟩ := ok_of_spec (alloc.vec.Vec.push_spec n2 75#u8
    (by rw [hn2v, hn1v, h0]; scalar_tac))
  have hok : octs o2 = [79, 75] := by rw [octs, ho2v, ho1v, h0]; rfl
  have hnak : octs n3 = [78, 65, 75] := by rw [octs, hn3v, hn2v, hn1v, h0]; rfl
  cases kind
  · exact ⟨o2, by simp only [server.reply.diagnostic, bind_ok, Bool.false_eq_true,
      ↓reduceIte, ho1, ho2], by rw [hok]; rfl⟩
  · exact ⟨o2, by simp only [server.reply.diagnostic, bind_ok, Bool.false_eq_true,
      ↓reduceIte, ho1, ho2], by rw [hok]; rfl⟩
  · exact ⟨n3, by simp only [server.reply.diagnostic, bind_ok, ↓reduceIte, hn1, hn2, hn3],
      by rw [hnak]; rfl⟩

theorem client_id_spec (q : server.reply.Request) :
    server.reply.client_id q = ok q.client_id := by
  unfold server.reply.client_id
  cases q.client_id <;> simp [bytes_clone]

theorem reply_ciaddr_spec (q : server.reply.Request) (kind : server.ReplyType) :
    server.reply.reply_ciaddr q kind =
      ok (if replyType kind == .ack && DhcpDecode.typeOf q.kind == .request then q.ciaddr
        else 0#u32) := by
  unfold server.reply.reply_ciaddr
  cases kind <;> cases q.kind <;> simp [replyType, DhcpDecode.typeOf]

theorem octs_new : octs (alloc.vec.Vec.new U8) = [] := rfl

/-- `reply_base` is `replyBase`. -/
theorem reply_base_spec {OUT : Usize} {cfg : server.ServerConfig}
    {c : DhcpEngineSpec.ServerConfig} (hc : Corresponds OUT cfg c)
    (q : server.reply.Request) (m : DhcpEngineSpec.Message) (hq : Copies q m)
    (kind : server.ReplyType) (own : U32) :
    ∃ r, server.reply.reply_base cfg q kind own = ok r ∧
      reply r = DhcpEngineSpec.replyBase c m (replyType kind) (w32 own) := by
  obtain ⟨d, hd, hdv⟩ := diagnostic_spec kind
  unfold server.reply.reply_base
  simp only [bytes_clone, reply_ciaddr_spec, client_id_spec, hd, bind_ok]
  cases kind <;> simp [replyType] at hdv <;>
    simp only [server.reply.boot_names, server.reply.boot_server, bytes_clone, bind_ok,
      Bool.false_eq_true, ↓reduceIte] <;>
    refine ⟨_, rfl, ?_⟩ <;>
    simp only [reply, DhcpEngineSpec.replyBase, hq.kind, hq.htype, hq.hwAddr, hq.xid,
      hq.broadcast, hq.ciaddr, hq.giaddr, hq.clientId, hc.bootServer, hc.serverName,
      hc.bootFile, replyType] <;>
    cases q.kind <;> simp [DhcpDecode.typeOf, DhcpClient.w32_zero, hdv, octs_new]

/-! ## The route -/

theorem w32_eq_zero (x : U32) : w32 x = 0 ↔ x = 0#u32 := by
  rw [← DhcpClient.w32_zero]; exact DhcpClient.w32_eq_iff x 0#u32

@[simp] theorem w32_max : w32 4294967295#u32 = 4294967295 := rfl

@[simp] theorem reply_serverId (r : server.Reply) : (reply r).serverId = some (w32 r.server_id) :=
  rfl

@[simp] theorem reply_yiaddr (r : server.Reply) : (reply r).yiaddr = w32 r.yiaddr := rfl

/-- `reply_destination` meets `ReplyRoute`: it is `serverDestination`, or
the limited broadcast when the reply would go to a hardware address the
lower layer cannot reach without ARP. -/
theorem reply_destination_spec (q : server.reply.Request) (m : DhcpEngineSpec.Message)
    (hq : Copies q m) (r : server.Reply) (u : server.Unicast) :
    ∃ d, server.reply.reply_destination q r u = ok d ∧
      DhcpEngineSpec.ReplyRoute m (reply r) (unicast u) (dest d) := by
  unfold server.reply.reply_destination
  cases hk : q.kind
  case Inform =>
    have hm : m.msgType = .inform := by rw [hq.kind, hk]; rfl
    refine ⟨_, by simp only [bind_ok, ↓reduceIte]; rfl, ?_⟩
    rw [DhcpEngineSpec.informRoute _ _ _ _ hm, hq.ciaddr]
    rfl
  all_goals
    have hm : (m.msgType == .inform) = false := by rw [hq.kind, hk]; rfl
    have hm' : m.msgType ≠ .inform := by rw [hq.kind, hk]; decide
    simp only [bind_ok, Bool.false_eq_true, ↓reduceIte]
    by_cases hg : q.giaddr = 0#u32
    · have hg' : m.giaddr = 0 := by rw [hq.giaddr, hg]; rfl
      simp only [hg, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
      cases hr : r.kind
      case Nak =>
        have hn : (reply r).msgType = .nak := by simp [reply, replyType, hr]
        simp only [bind_ok, ↓reduceIte]
        refine ⟨_, rfl, Or.inl ⟨?_, fun _ _ _ h => absurd hn h⟩⟩
        simp [DhcpEngineSpec.serverDestination, hm, hg', hn, dest]
      all_goals
        have hn : (reply r).msgType ≠ .nak := by simp [reply, replyType, hr]
        have hn' : ((reply r).msgType == .nak) = false := by simp [reply, replyType, hr]
        simp only [bind_ok, Bool.false_eq_true, ↓reduceIte]
        by_cases hc : q.ciaddr = 0#u32
        · have hc' : m.ciaddr = 0 := by rw [hq.ciaddr, hc]; rfl
          simp only [hc, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
          -- No relay, no NAK, no 'ciaddr': on request broadcast, else to
          -- the offered address at the hardware address when the lower
          -- layer can reach it there, broadcast when it cannot.
          cases hb : q.broadcast
          · have hb' : m.broadcast = false := by rw [hq.broadcast, hb]
            cases u
            · refine ⟨_, by simp only [Bool.false_eq_true, ↓reduceIte, bind_ok, bytes_clone]; rfl,
                Or.inl ⟨?_, fun _ _ _ _ _ => rfl⟩⟩
              simp [DhcpEngineSpec.serverDestination, hm, hg', hc', hb', hn', dest, hq.hwAddr]
            · refine ⟨_, by simp only [Bool.false_eq_true, ↓reduceIte, bind_ok]; rfl, Or.inr ?_⟩
              simp [hg', hc', hb', hm', hn, dest, unicast]
          · have hb' : m.broadcast = true := by rw [hq.broadcast, hb]
            refine ⟨_, by simp only [↓reduceIte]; rfl,
              Or.inl ⟨?_, fun _ _ h => by rw [hb'] at h; cases h⟩⟩
            simp [DhcpEngineSpec.serverDestination, hm, hg', hc', hb', hn', dest]
        · have hc' : m.ciaddr ≠ 0 := by rw [hq.ciaddr, Ne, w32_eq_zero]; exact hc
          have hcb : (q.ciaddr != 0#u32) = true := by simpa using hc
          simp only [hcb, ↓reduceIte]
          refine ⟨_, rfl, Or.inl ⟨?_, fun _ h => absurd h hc'⟩⟩
          simp [DhcpEngineSpec.serverDestination, hm, hg', hn', dest,
            hq.ciaddr, w32_eq_zero, hc]
    · have hg' : m.giaddr ≠ 0 := by rw [hq.giaddr, Ne, w32_eq_zero]; exact hg
      have hgb : (q.giaddr != 0#u32) = true := by simpa using hg
      simp only [hgb, ↓reduceIte]
      refine ⟨_, rfl, Or.inl ⟨?_, fun h => absurd h hg'⟩⟩
      simp [DhcpEngineSpec.serverDestination, hm, dest, hq.giaddr, w32_eq_zero, hg]

#print axioms diagnostic_spec
#print axioms reply_base_spec
#print axioms reply_destination_spec

end DhcpServer
