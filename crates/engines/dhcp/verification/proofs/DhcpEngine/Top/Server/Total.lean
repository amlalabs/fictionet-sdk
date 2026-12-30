import DhcpEngine.Top.Server.Top
import DhcpEngine.Step.Server.Total.Tick
import DhcpEngine.Step.Server.Total.Discover
import DhcpEngine.Step.Server.Total.Request
import DhcpEngine.Step.Server.Total.Notice
import DhcpEngine.Effect.Server.Budget.ReplyBytesMax
import DhcpEngine.Effect.Server.Top.Receive

/-! # The server never panics

`receive_total`: from every state the invariant holds in, `Server::receive`
returns on every payload, interface and reply buffer; with `tick_total`,
every call returns (the translation's `fail` is a Rust panic: an overflow,
an index or a slice out of bounds). `read_total` is `Request::read`'s part.

`server_never_panics`: every state a run from `Server::new` reaches, on
every configuration it accepts and every lawful memory, returns from every
`tick` and every `receive` (`NeverPanics`). The run keeps the invariant
(`DhcpServerRun.prefix_ok` from the call contracts of `server_meets_rfc`). -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp fictionet_proto_dhcp
open DhcpServerView DhcpServerInv DhcpServerRun DhcpServerStep
open DhcpAddress (num)

namespace DhcpServerTotal

variable {M B O D Pl J : Type}

/-- `Request::read` returns on every payload, into every joined-value arena
of at least `JOINED_BYTES` octets. -/
theorem read_total (payload arena : Slice U8) (hroom : 196521 ≤ arena.val.length) :
    ∃ x, server.request.Request.read payload arena = ok x := by
  obtain ⟨dr, hdr, -⟩ := DhcpDecode.decode_spec payload
  cases dr with
  | Err e => exact ⟨_, DhcpServerReq.read_refused payload arena hdr⟩
  | Ok m =>
  obtain ⟨rd0, okq, -, ⟨hdir, -⟩⟩ := DhcpRfc.direction_rfc payload m hdr
  cases okq with
  | false => exact ⟨_, DhcpServerReq.read_wrong_way payload arena hdr hdir⟩
  | true =>
  obtain ⟨rs⟩ := DhcpServerRead.scalars_spec payload m arena hdr hroom
  have hl1 := rs.arena_len
  obtain ⟨rl⟩ := DhcpServerRead.lists_spec payload m rs.arena' hdr (by omega)
  obtain ⟨rm⟩ := DhcpServerRead.msg_spec payload m hdr
  have hl := rm.len_ge
  obtain ⟨a, ha, -⟩ := DhcpServerRead.chaddr_spec payload (by omega)
  exact ⟨_, DhcpServerReq.read_some payload arena hdr hdir rs.result rl.result ha⟩

/-- `receive` returns from every invariant state. -/
theorem receive_total (inst : server.Memory M B O D Pl J) (laws : Laws inst)
    (config : server.config.Config) (s : server.Server M B O D Pl J) (hinv : Inv inst config s)
    (payload : Slice U8) (iface : core.net.ip_addr.Ipv4Addr) (out : Slice U8) :
    ∃ x, server.Server.receive inst s payload iface out = ok x := by
  by_cases hlen : Slice.len out < server.budget.REPLY_BYTES_MAX
  · exact ⟨_, (DhcpEffect.Server.receive_effect inst s payload iface out _).2 (.short hlen)⟩
  have hroom : 548 ≤ out.val.length := by
    simp only [DhcpServerEffect.REPLY_BYTES_MAX_eq, Slice.len] at hlen
    scalar_tac
  obtain ⟨sl, back, hsl, ⟨hmut, hback⟩⟩ := laws.joined s.arenas.joined
  have hsll : 196521 ≤ sl.val.length := by
    have := hinv.joined
    simp only [viewOf, hsl, Result.match.ok] at this
    exact this
  obtain ⟨⟨v, a'⟩, hrd⟩ := read_total payload sl hsll
  have run := DhcpEffect.Server.receive_effect inst s payload iface out
  cases v with
  | none => exact ⟨_, (run _).2 (.unread hlen hmut hrd)⟩
  | some r =>
    obtain ⟨hal, hreq, hkey, hreqs⟩ := DhcpServerRead.read_contract payload sl _ a' hsll hrd
    have hview : viewOf inst.coreconvertAsRefSelf_JoinedSliceU8Inst (back a') = a'.val := by
      simp only [viewOf, hback a' (by simp [Slice.length, hal]), Result.match.ok]
    have hinv1 : Inv inst config (DhcpServerCall.withJoined s (back a')) :=
      DhcpServerCall.inv_withJoined (back a') hinv (by rw [hview]; omega)
    have hj1 : joinedOf inst (DhcpServerCall.withJoined s (back a')) = a'.val := hview
    have prem : Premises inst config (DhcpServerCall.withJoined s (back a')) r
        (msgOf (octs payload.val)) out :=
      { laws := laws, inv := hinv1, req := hj1 ▸ hreq, out_len := hroom,
        key_facts := hj1 ▸ hkey, reqs_facts := hj1 ▸ hreqs }
    cases hk : r.kind with
    | Discover =>
      obtain ⟨x, hc⟩ := DhcpServerTotalDiscover.discover_total inst config _ r _
        (num iface) out prem
      exact ⟨_, (run _).2 (.discover hlen hmut hrd hk hc)⟩
    | Request =>
      obtain ⟨x, hc⟩ := DhcpServerTotalRequest.request_total inst config _ r _
        (num iface) out prem hk
      exact ⟨_, (run _).2 (.request hlen hmut hrd hk hc)⟩
    | Decline =>
      obtain ⟨⟨o1, x1⟩, hc⟩ := DhcpServerTotalNotice.decline_total inst laws config _ hinv1 r _
        (num iface) prem.req prem.key_facts
      exact ⟨_, (run _).2 (.decline hlen hmut hrd hk hc)⟩
    | Release =>
      obtain ⟨⟨o1, x1⟩, hc⟩ := DhcpServerTotalNotice.release_total inst laws config _ hinv1 r _
        (num iface) prem.req prem.key_facts
      exact ⟨_, (run _).2 (.release hlen hmut hrd hk hc)⟩
    | Inform =>
      obtain ⟨⟨o1, x1⟩, hc⟩ := DhcpServerTotalNotice.inform_total inst config _ r _ out prem
      exact ⟨_, (run _).2 (.inform hlen hmut hrd hk hc)⟩
    | Offer => exact ⟨_, (run _).2 (.silent hlen hmut hrd (Or.inl hk))⟩
    | Ack => exact ⟨_, (run _).2 (.silent hlen hmut hrd (Or.inr (Or.inl hk)))⟩
    | Nak => exact ⟨_, (run _).2 (.silent hlen hmut hrd (Or.inr (Or.inr hk)))⟩

/-- Every call from every invariant state returns. -/
theorem call_total (inst : server.Memory M B O D Pl J) (laws : Laws inst)
    (config : server.config.Config) (s : server.Server M B O D Pl J) (hinv : Inv inst config s) :
    (∀ ms, ∃ r, server.Server.tick inst s ms = ok r) ∧
    (∀ payload iface out, ∃ r, server.Server.receive inst s payload iface out = ok r) :=
  ⟨DhcpServerTotalTick.tick_total inst laws config s hinv,
    receive_total inst laws config s hinv⟩

/-- The server never panics: from every state a run from `Server::new`
reaches, on every configuration it accepts and every lawful memory, every
`tick` and every `receive` returns. -/
theorem server_never_panics (inst : server.Memory M B O D Pl J) :
    NeverPanics inst := by
  intro hb ho hd hp hj config arenas now restored s0 hs0 n st call ans hst hcalls
  have laws : Laws inst := ⟨hb, ho, hd, hp, hj⟩
  have hcall := DhcpServerTop.server_call_contract inst
  have h0 : Inv inst config (st 0) :=
    hst ▸ DhcpServerRestore.new_contract inst laws config arenas now restored s0 hs0
  have hn := (prefix_ok inst config (fun s c a s' hi hc => hcall laws config s c a s' hi hc)
    st call ans h0 n hcalls).1
  exact call_total inst laws config (st n) hn

end DhcpServerTotal
