import DhcpEngineServerTop
import DhcpEngineServerTotalTick
import DhcpEngineServerTotalRequest
import DhcpEngineServerTotalNotice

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

/-- `Request::read` returns on every payload. -/
theorem read_total (payload : Slice U8) (idmax : Usize) :
    ∃ x, server.request.Request.read payload idmax = ok x := by
  unfold server.request.Request.read
  by_cases hbig : Slice.len payload > server.request.REQUEST_BYTES_MAX
  · simp only [hbig, ↓reduceIte]; exact ⟨_, rfl⟩
  simp only [hbig, ↓reduceIte]
  have hmax : server.request.REQUEST_BYTES_MAX = 1472#usize := by
    unfold server.request.REQUEST_BYTES_MAX; rfl
  have hle : payload.val.length ≤ 1472 := by
    rw [hmax] at hbig
    scalar_tac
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
  have hroom : payload.val.length ≤
      (Array.to_slice (Array.repeat 1472#usize 0#u8)).val.length := by
    rw [DhcpServerRead.to_slice_length]; exact hle
  obtain ⟨so, sc1, hs, -, -⟩ := DhcpServerRead.scalars_spec payload m _ hdr hroom
  simp only [↓reduceIte, lift, Array.to_slice_mut, bind_ok, uncurry, hs]
  cases so with
  | none => exact ⟨_, rfl⟩
  | some s2 =>
  obtain ⟨lo, sc2, hlo, -⟩ := DhcpServerRead.lists_spec payload m (Array.to_slice
    (Array.from_slice (Array.repeat 1472#usize 0#u8) sc1)) hdr
    (by rw [DhcpServerRead.to_slice_length]; exact hle)
  simp only [hlo, bind_ok, uncurry]
  cases lo with
  | none => exact ⟨_, rfl⟩
  | some l =>
  by_cases hid : l.client_id.length > idmax
  · simp only [hid, ↓reduceIte]; exact ⟨_, rfl⟩
  obtain ⟨-, -, -, -, -, hl⟩ := DhcpServerRead.msg_spec payload m hdr
  obtain ⟨a, ha, -⟩ := DhcpServerRead.chaddr_spec payload (by omega)
  simp only [hid, ↓reduceIte, ha, bind_ok]
  exact ⟨_, rfl⟩

/-- `receive` returns from every invariant state. -/
theorem receive_total {M B O D : Type} (inst : server.Memory M B O D) (laws : Laws inst)
    (config : server.config.Config) (s : server.Server M B O D) (hinv : Inv inst config s)
    (payload : Slice U8) (iface : U32) (out : Slice U8) :
    ∃ x, server.Server.receive inst s payload iface out = ok x := by
  unfold server.Server.receive
  by_cases hlen : out.len < server.budget.REPLY_BYTES_MAX
  · simp only [hlen, ↓reduceIte]; exact ⟨_, rfl⟩
  simp only [hlen, ↓reduceIte]
  have hroom : 548 ≤ out.val.length := by
    simp only [server.budget.REPLY_BYTES_MAX, Slice.len] at hlen
    scalar_tac
  obtain ⟨v, hrd⟩ := read_total payload s.config.client_id_bytes_max
  rw [hrd, bind_ok]
  cases v with
  | none => exact ⟨_, rfl⟩
  | some r =>
    obtain ⟨hreq, -, -, hkey, hreqs⟩ := DhcpServerRead.read_contract payload _ r hrd
    simp only
    cases hk : r.kind with
    | Discover =>
      exact DhcpServerTotalDiscover.discover_total inst laws config s hinv r _ iface out hreq
        hroom hkey hreqs
    | Request =>
      exact DhcpServerTotalRequest.request_total inst laws config s hinv r _ iface out hreq hroom
        hkey hreqs
    | Decline =>
      obtain ⟨⟨o1, x1⟩, hc⟩ := DhcpServerTotalNotice.decline_total inst laws config s hinv r _
        iface hreq hkey
      rw [hc, DhcpServerDraft.bind_ok₂]
      exact ⟨_, rfl⟩
    | Release =>
      obtain ⟨⟨o1, x1⟩, hc⟩ := DhcpServerTotalNotice.release_total inst laws config s hinv r _
        iface hreq hkey
      rw [hc, DhcpServerDraft.bind_ok₂]
      exact ⟨_, rfl⟩
    | Inform =>
      obtain ⟨⟨o1, x1⟩, hc⟩ := DhcpServerTotalNotice.inform_total inst config s hinv r _ out
        hreq hroom hkey hreqs
      rw [hc, DhcpServerDraft.bind_ok₂]
      exact ⟨_, rfl⟩
    | Offer => exact ⟨_, rfl⟩
    | Ack => exact ⟨_, rfl⟩
    | Nak => exact ⟨_, rfl⟩

/-- Every call from every invariant state returns. -/
theorem call_total {M B O D : Type} (inst : server.Memory M B O D) (laws : Laws inst)
    (config : server.config.Config) (s : server.Server M B O D) (hinv : Inv inst config s) :
    (∀ ms, ∃ r, server.Server.tick inst s ms = ok r) ∧
    (∀ payload iface out, ∃ r, server.Server.receive inst s payload iface out = ok r) :=
  ⟨DhcpServerTotalTick.tick_total inst laws config s hinv,
    receive_total inst laws config s hinv⟩

/-- The server never panics: from every state a run from `Server::new`
reaches, on every configuration it accepts and every lawful memory, every
`tick` and every `receive` returns. -/
theorem server_never_panics {M B O D : Type} (inst : server.Memory M B O D) :
    NeverPanics inst := by
  intro hb ho hd config arenas now restored s0 hs0 n st call ans hst hcalls
  have laws : Laws inst := ⟨hb, ho, hd⟩
  have hcall := DhcpServerCall.call_contract DhcpServerRead.read_contract
    (DhcpServerDiscover.discover_contract DhcpServerGrantReply.grant_contract inst)
    (DhcpServerRequest.request_contract inst DhcpServerGrantReply.grant_contract
      (DhcpServerNak.nak_contract inst))
    (DhcpServerNotice.decline_contract inst) (DhcpServerNotice.release_contract inst)
    (DhcpServerInform.inform_contract inst DhcpServerInformNone.inform_reply_contract)
    (DhcpServerTick.tick_contract inst) (DhcpServerTick.tick_false inst)
  have h0 : Inv inst config (st 0) :=
    hst ▸ DhcpServerRestore.new_contract inst laws config arenas now restored s0 hs0
  have hn := (prefix_ok inst config (fun s c a s' hi hc => hcall laws config s c a s' hi hc)
    st call ans h0 n hcalls).1
  exact call_total inst laws config (st n) hn

#print axioms server_never_panics

end DhcpServerTotal
