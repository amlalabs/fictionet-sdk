import DhcpEngine.Top.Server.Top
import DhcpEngine.Step.Server.Total.Tick
import DhcpEngine.Step.Server.Total.Discover
import DhcpEngine.Step.Server.Total.Request
import DhcpEngine.Step.Server.Total.Notice

/-! # The server never panics

`receive_total`: from every state the invariant holds in, `Server::receive`
returns on every payload, interface and reply buffer; with `tick_total`,
every call returns (the translation's `fail` is a Rust panic: an overflow,
an index or a slice out of bounds). `read_total` is `Request::read`'s part.

`server_never_panics`: every state a run from `Server::new` reaches, on
every configuration it accepts and every lawful memory, returns from every
`tick` and every `receive` (`NeverPanics`). The run keeps the invariant
(`DhcpServerRun.prefix_ok` from the call contracts of `server_meets_rfc`). -/

set_option linter.unusedSimpArgs false

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp fictionet_proto_dhcp
open DhcpServerView DhcpServerInv DhcpServerRun DhcpServerStep

namespace DhcpServerTotal

/-- `Request::read` returns on every payload, into every joined-value arena
of at least `JOINED_BYTES` octets. -/
theorem read_total (payload arena : Slice U8) (hroom : 196521 ≤ arena.val.length) :
    ∃ x, server.request.Request.read payload arena = ok x := by
  unfold server.request.Request.read
  obtain ⟨dr, hdr, -⟩ := DhcpDecode.decode_spec payload
  rw [hdr, bind_ok]
  cases dr with
  | Err e => exact ⟨_, rfl⟩
  | Ok m =>
  obtain ⟨rd0, okq, -, hdir, -⟩ := DhcpRfc.direction_rfc payload m hdr
  simp only [hdir, bind_ok]
  cases okq with
  | false => exact ⟨_, rfl⟩
  | true =>
  obtain ⟨s2, a1, hs, hl1, -⟩ := DhcpServerRead.scalars_spec payload m arena hdr hroom
  simp only [↓reduceIte, hs, bind_ok, uncurry]
  obtain ⟨l, a2, hlo, -⟩ := DhcpServerRead.lists_spec payload m a1 hdr (by omega)
  obtain ⟨-, -, -, -, -, hl⟩ := DhcpServerRead.msg_spec payload m hdr
  obtain ⟨a, ha, -⟩ := DhcpServerRead.chaddr_spec payload (by omega)
  simp only [hlo, bind_ok, uncurry, ha]
  exact ⟨_, rfl⟩

/-- `receive` returns from every invariant state. -/
theorem receive_total {M B O D J : Type} (inst : server.Memory M B O D J) (laws : Laws inst)
    (config : server.config.Config) (s : server.Server M B O D J) (hinv : Inv inst config s)
    (payload : Slice U8) (iface : U32) (out : Slice U8) :
    ∃ x, server.Server.receive inst s payload iface out = ok x := by
  unfold server.Server.receive
  by_cases hlen : out.len < server.budget.REPLY_BYTES_MAX
  · simp only [hlen, ↓reduceIte]; exact ⟨_, rfl⟩
  simp only [hlen, ↓reduceIte]
  have hroom : 548 ≤ out.val.length := by
    simp only [server.budget.REPLY_BYTES_MAX, Slice.len] at hlen
    scalar_tac
  obtain ⟨sl, back, hsl, hmut, hback⟩ := laws.joined s.arenas.joined
  have hsll : 196521 ≤ sl.val.length := by
    have := hinv.joined
    simp only [viewOf, hsl, Result.match.ok] at this
    exact this
  obtain ⟨⟨v, a'⟩, hrd⟩ := read_total payload sl hsll
  simp only [hmut, bind_ok, uncurry, hrd]
  cases v with
  | none => exact ⟨_, rfl⟩
  | some r =>
    obtain ⟨hal, hreq, hkey, hreqs⟩ := DhcpServerRead.read_contract payload sl _ a' hsll hrd
    have hview : viewOf inst.coreconvertAsRefSelf_JoinedSliceU8Inst (back a') = a'.val := by
      simp only [viewOf, hback a' (by simp [Slice.length, hal]), Result.match.ok]
    have hinv1 : Inv inst config (DhcpServerCall.withJoined s (back a')) :=
      DhcpServerCall.inv_withJoined (back a') hinv (by rw [hview]; omega)
    have hj1 : joinedOf inst (DhcpServerCall.withJoined s (back a')) = a'.val := hview
    have prem : Premises inst config (DhcpServerCall.withJoined s (back a')) r
        (msgOf (octs payload.val)) out :=
      ⟨laws, hinv1, hj1 ▸ hreq, hroom, hj1 ▸ hkey, hj1 ▸ hreqs⟩
    simp only
    cases hk : r.kind with
    | Discover =>
      exact DhcpServerTotalDiscover.discover_total inst config _ r _ iface out prem
    | Request =>
      exact DhcpServerTotalRequest.request_total inst config _ r _ iface out prem hk
    | Decline =>
      obtain ⟨⟨o1, x1⟩, hc⟩ := DhcpServerTotalNotice.decline_total inst laws config _ hinv1 r _
        iface prem.2.2.1 prem.2.2.2.2.1
      rw [hc, DhcpServerDraft.bind_ok₂]
      exact ⟨_, rfl⟩
    | Release =>
      obtain ⟨⟨o1, x1⟩, hc⟩ := DhcpServerTotalNotice.release_total inst laws config _ hinv1 r _
        iface prem.2.2.1 prem.2.2.2.2.1
      rw [hc, DhcpServerDraft.bind_ok₂]
      exact ⟨_, rfl⟩
    | Inform =>
      obtain ⟨⟨o1, x1⟩, hc⟩ := DhcpServerTotalNotice.inform_total inst config _ r _ out prem
      rw [hc, DhcpServerDraft.bind_ok₂]
      exact ⟨_, rfl⟩
    | Offer => exact ⟨_, rfl⟩
    | Ack => exact ⟨_, rfl⟩
    | Nak => exact ⟨_, rfl⟩

/-- Every call from every invariant state returns. -/
theorem call_total {M B O D J : Type} (inst : server.Memory M B O D J) (laws : Laws inst)
    (config : server.config.Config) (s : server.Server M B O D J) (hinv : Inv inst config s) :
    (∀ ms, ∃ r, server.Server.tick inst s ms = ok r) ∧
    (∀ payload iface out, ∃ r, server.Server.receive inst s payload iface out = ok r) :=
  ⟨DhcpServerTotalTick.tick_total inst laws config s hinv,
    receive_total inst laws config s hinv⟩

/-- The server never panics: from every state a run from `Server::new`
reaches, on every configuration it accepts and every lawful memory, every
`tick` and every `receive` returns. -/
theorem server_never_panics {M B O D J : Type} (inst : server.Memory M B O D J) :
    NeverPanics inst := by
  intro hb ho hd hj config arenas now restored s0 hs0 n st call ans hst hcalls
  have laws : Laws inst := ⟨hb, ho, hd, hj⟩
  have hcall := DhcpServerTop.server_call_contract inst
  have h0 : Inv inst config (st 0) :=
    hst ▸ DhcpServerRestore.new_contract inst laws config arenas now restored s0 hs0
  have hn := (prefix_ok inst config (fun s c a s' hi hc => hcall laws config s c a s' hi hc)
    st call ans h0 n hcalls).1
  exact call_total inst laws config (st n) hn

#print axioms server_never_panics

end DhcpServerTotal
