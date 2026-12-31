import DhcpEngine.Record.Address
import DhcpEngine.Lemmas.Server.Lib
import DhcpEngine.Lemmas.Server.Select.Items

/-! # `Server::receive`, the one place proofs read it

`receive payload interface out`: refused, changing nothing, when `out`
cannot hold a reply (`REPLY_BYTES_MAX`); else the payload is read into the
joined arena (`Request::read`): refused when it is no request, else handed
by its message type to `discover`, `acknowledge::State::request`,
`decline`, `release` or `inform`, and silent for the types a server never
takes (DHCPOFFER, DHCPACK, DHCPNAK).

Form: branching (eight outcomes). `ReceiveRun` has one constructor per
outcome and `receive_effect` is the iff. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp
open DhcpServerEffect
open DhcpAddress (num)

set_option autoImplicit false

namespace DhcpEffect.Server

variable {M B O D Pl J Po Va Pa Cl Cs Su : Type}

/-- A run of `Server::receive`, one constructor per outcome. -/
inductive ReceiveRun (inst : server.Memory M B O D Pl J Po Va Pa Cl Cs Su)
    (s : server.State M B O D Pl J Po Va Pa Cl Cs Su) (config : server.config.Config)
    (payload : Slice U8) (iface : core.net.ip_addr.Ipv4Addr) (out : Slice U8) :
    server.Outcome × server.State M B O D Pl J Po Va Pa Cl Cs Su × Slice U8 → Prop
  /-- `out` cannot hold a reply: refused. -/
  | short (short : Slice.len out < server.budget.REPLY_BYTES_MAX) :
      ReceiveRun inst s config payload iface out (.Refused, s, out)
  /-- The payload is no request: refused, the joined arena as `read` left it. -/
  | unread {sl a1 : Slice U8} {back : Slice U8 → J}
      (room : ¬ Slice.len out < server.budget.REPLY_BYTES_MAX)
      (view : inst.coreconvertAsMutSelf_JoinedSliceU8Inst.as_mut s.joined = ok (sl, back))
      (read : server.request.Request.read payload sl = ok (none, a1)) :
      ReceiveRun inst s config payload iface out
        (.Refused, { s with joined := back a1 }, out)
  /-- A DHCPDISCOVER: `discover`'s answer. -/
  | discover {sl a1 : Slice U8} {back : Slice U8 → J} {r : server.request.Request}
      {res : server.Outcome × server.State M B O D Pl J Po Va Pa Cl Cs Su × Slice U8}
      (room : ¬ Slice.len out < server.budget.REPLY_BYTES_MAX)
      (view : inst.coreconvertAsMutSelf_JoinedSliceU8Inst.as_mut s.joined = ok (sl, back))
      (read : server.request.Request.read payload sl = ok (some r, a1))
      (kind : r.kind = .Discover)
      (answer : server.receive.State.discover inst
        { s with joined := back a1 } config r (num iface) out = ok res) :
      ReceiveRun inst s config payload iface out res
  /-- A DHCPREQUEST: `acknowledge::State::request`'s answer. -/
  | request {sl a1 : Slice U8} {back : Slice U8 → J} {r : server.request.Request}
      {res : server.Outcome × server.State M B O D Pl J Po Va Pa Cl Cs Su × Slice U8}
      (room : ¬ Slice.len out < server.budget.REPLY_BYTES_MAX)
      (view : inst.coreconvertAsMutSelf_JoinedSliceU8Inst.as_mut s.joined = ok (sl, back))
      (read : server.request.Request.read payload sl = ok (some r, a1))
      (kind : r.kind = .Request)
      (answer : server.acknowledge.State.request inst
        { s with joined := back a1 } config r (num iface) out = ok res) :
      ReceiveRun inst s config payload iface out res
  /-- A DHCPDECLINE: `decline`'s answer, `out` untouched. -/
  | decline {sl a1 : Slice U8} {back : Slice U8 → J} {r : server.request.Request}
      {o1 : server.Outcome} {x1 : server.State M B O D Pl J Po Va Pa Cl Cs Su}
      (room : ¬ Slice.len out < server.budget.REPLY_BYTES_MAX)
      (view : inst.coreconvertAsMutSelf_JoinedSliceU8Inst.as_mut s.joined = ok (sl, back))
      (read : server.request.Request.read payload sl = ok (some r, a1))
      (kind : r.kind = .Decline)
      (answer : server.notice.State.decline inst
        { s with joined := back a1 } config r (num iface) = ok (o1, x1)) :
      ReceiveRun inst s config payload iface out (o1, x1, out)
  /-- A DHCPRELEASE: `release`'s answer, `out` untouched. -/
  | release {sl a1 : Slice U8} {back : Slice U8 → J} {r : server.request.Request}
      {o1 : server.Outcome} {x1 : server.State M B O D Pl J Po Va Pa Cl Cs Su}
      (room : ¬ Slice.len out < server.budget.REPLY_BYTES_MAX)
      (view : inst.coreconvertAsMutSelf_JoinedSliceU8Inst.as_mut s.joined = ok (sl, back))
      (read : server.request.Request.read payload sl = ok (some r, a1))
      (kind : r.kind = .Release)
      (answer : server.notice.State.release inst
        { s with joined := back a1 } config r (num iface) = ok (o1, x1)) :
      ReceiveRun inst s config payload iface out (o1, x1, out)
  /-- A DHCPINFORM: `inform`'s answer; the server keeps its state. -/
  | inform {sl a1 : Slice U8} {back : Slice U8 → J} {r : server.request.Request}
      {o1 : server.Outcome} {out1 : Slice U8}
      (room : ¬ Slice.len out < server.budget.REPLY_BYTES_MAX)
      (view : inst.coreconvertAsMutSelf_JoinedSliceU8Inst.as_mut s.joined = ok (sl, back))
      (read : server.request.Request.read payload sl = ok (some r, a1))
      (kind : r.kind = .Inform)
      (answer : server.notice.State.inform inst
        { s with joined := back a1 } config r out = ok (o1, out1)) :
      ReceiveRun inst s config payload iface out
        (o1, { s with joined := back a1 }, out1)
  /-- A DHCPOFFER, DHCPACK or DHCPNAK: silent. -/
  | silent {sl a1 : Slice U8} {back : Slice U8 → J} {r : server.request.Request}
      (room : ¬ Slice.len out < server.budget.REPLY_BYTES_MAX)
      (view : inst.coreconvertAsMutSelf_JoinedSliceU8Inst.as_mut s.joined = ok (sl, back))
      (read : server.request.Request.read payload sl = ok (some r, a1))
      (kind : r.kind = .Offer ∨ r.kind = .Ack ∨ r.kind = .Nak) :
      ReceiveRun inst s config payload iface out
        (.Silent, { s with joined := back a1 }, out)

theorem receive_to_run (inst : server.Memory M B O D Pl J Po Va Pa Cl Cs Su)
    (s : server.State M B O D Pl J Po Va Pa Cl Cs Su) (config : server.config.Config)
    (payload : Slice U8) (iface : core.net.ip_addr.Ipv4Addr) (out : Slice U8)
    (res : server.Outcome × server.State M B O D Pl J Po Va Pa Cl Cs Su × Slice U8)
    (h : server.State.receive inst s config payload iface out = ok res) :
    ReceiveRun inst s config payload iface out res := by
  unfold server.State.receive at h
  simp only [DhcpAddress.to_bits_eq, bind_ok] at h
  by_cases hlen : Slice.len out < server.budget.REPLY_BYTES_MAX
  · simp only [hlen, ↓reduceIte] at h
    cases ok_inj h; exact .short hlen
  simp only [hlen, ↓reduceIte] at h
  obtain ⟨⟨sl, back⟩, hmut, h⟩ := bind_ok_iff.1 h
  obtain ⟨⟨v, a1⟩, hrd, h⟩ := bind_ok_iff.1 h
  simp only [uncurry] at h
  cases v with
  | none => cases ok_inj h; exact .unread hlen hmut hrd
  | some r =>
    simp only at h
    cases hk : r.kind <;> simp only [hk] at h
    case Discover => exact .discover hlen hmut hrd hk h
    case Request => exact .request hlen hmut hrd hk h
    case Decline =>
      obtain ⟨⟨o1, x1⟩, hc, h⟩ := bind_ok_iff.1 h
      cases ok_inj h; exact .decline hlen hmut hrd hk hc
    case Release =>
      obtain ⟨⟨o1, x1⟩, hc, h⟩ := bind_ok_iff.1 h
      cases ok_inj h; exact .release hlen hmut hrd hk hc
    case Inform =>
      obtain ⟨⟨o1, x1⟩, hc, h⟩ := bind_ok_iff.1 h
      cases ok_inj h; exact .inform hlen hmut hrd hk hc
    case Offer => cases ok_inj h; exact .silent hlen hmut hrd (Or.inl hk)
    case Ack => cases ok_inj h; exact .silent hlen hmut hrd (Or.inr (Or.inl hk))
    case Nak => cases ok_inj h; exact .silent hlen hmut hrd (Or.inr (Or.inr hk))

theorem receive_of_run (inst : server.Memory M B O D Pl J Po Va Pa Cl Cs Su)
    (s : server.State M B O D Pl J Po Va Pa Cl Cs Su) (config : server.config.Config)
    (payload : Slice U8) (iface : core.net.ip_addr.Ipv4Addr) (out : Slice U8)
    (res : server.Outcome × server.State M B O D Pl J Po Va Pa Cl Cs Su × Slice U8)
    (hr : ReceiveRun inst s config payload iface out res) :
    server.State.receive inst s config payload iface out = ok res := by
  unfold server.State.receive
  simp only [DhcpAddress.to_bits_eq, bind_ok]
  cases hr with
  | short hlen => simp only [hlen, ↓reduceIte]
  | unread hlen hmut hrd => simp only [hlen, ↓reduceIte, hmut, bind_ok, uncurry, hrd]
  | discover hlen hmut hrd hk hc => simp only
      [hlen, ↓reduceIte, hmut, bind_ok, uncurry, hrd, hk, hc]
  | request hlen hmut hrd hk hc => simp only [hlen, ↓reduceIte, hmut, bind_ok, uncurry, hrd, hk, hc]
  | decline hlen hmut hrd hk hc =>
    simp only [hlen, ↓reduceIte, hmut, bind_ok, uncurry, hrd, hk]
    rw [hc, DhcpServerDraft.bind_ok₂]
  | release hlen hmut hrd hk hc =>
    simp only [hlen, ↓reduceIte, hmut, bind_ok, uncurry, hrd, hk]
    rw [hc, DhcpServerDraft.bind_ok₂]
  | inform hlen hmut hrd hk hc =>
    simp only [hlen, ↓reduceIte, hmut, bind_ok, uncurry, hrd, hk]
    rw [hc, DhcpServerDraft.bind_ok₂]
  | silent hlen hmut hrd hk =>
    simp only [hlen, ↓reduceIte, hmut, bind_ok, uncurry, hrd]
    rcases hk with hk | hk | hk <;> simp only [hk]

/-- The effect lemma of `Server::receive`. -/
theorem receive_effect (inst : server.Memory M B O D Pl J Po Va Pa Cl Cs Su)
    (s : server.State M B O D Pl J Po Va Pa Cl Cs Su) (config : server.config.Config)
    (payload : Slice U8) (iface : core.net.ip_addr.Ipv4Addr) (out : Slice U8)
    (res : server.Outcome × server.State M B O D Pl J Po Va Pa Cl Cs Su × Slice U8) :
    server.State.receive inst s config payload iface out = ok res ↔
      ReceiveRun inst s config payload iface out res :=
  ⟨receive_to_run inst s config payload iface out res, receive_of_run inst s config payload iface
      out res⟩

end DhcpEffect.Server
