import DhcpEngineServerNotice
import DhcpEngineServerTotalGrant

/-! # DHCPDECLINE, DHCPRELEASE and DHCPINFORM never panic

`decline_total`, `release_total` and `inform_total`: from every invariant
state, on every request `read` accepts, each method returns. The binding row
they read and write is the one `client_row` finds, below the table's
length; `mark_declined` returns on every table (`mark_declined_spec`); the
DHCPINFORM reply is `parameters_only_total`'s. -/

set_option linter.unusedSimpArgs false

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp fictionet_proto_dhcp
open DhcpServerView DhcpServerInv DhcpServerRun DhcpServerStep DhcpServerTable DhcpServerNotice
  DhcpServerTotalGrant

namespace DhcpServerTotalNotice

variable {M B O D J : Type} (inst : server.Memory M B O D J)

/-- The row `client_row` finds is below the binding table's length. -/
theorem client_row_lt (laws : Laws inst) {config : server.config.Config}
    {s : server.Server M B O D J} (hinv : Inv inst config s) {r : server.request.Request}
    {m : Dhcp.Message} (req : ReqOf r m) (iface : U32) {k : server.Key}
    (hk : server.request.Request.key r = ok k) (hkm : keyOf k = m.key) (hkl : k.length.val ≤ 255) :
    ∃ row, server.notice.Server.client_row inst s r iface = ok row ∧
      ∀ j, row = some j → j.val < s.bindings_len.val := by
  obtain ⟨row, hrow, hrs⟩ := client_row_spec laws hinv req iface hk hkm hkl
  refine ⟨row, hrow, fun j hj => ?_⟩
  subst hj
  obtain ⟨hj, -⟩ := hrs
  have : (rowsOf inst s).length ≤ s.bindings_len.val := by
    unfold rowsOf; simp
  omega

theorem decline_total (laws : Laws inst) (config : server.config.Config)
    (s : server.Server M B O D J) (hinv : Inv inst config s) (r : server.request.Request)
    (m : Dhcp.Message) (iface : U32) (hreq : ReqOf r m)
    (hkey : ∃ k, server.request.Request.key r = ok k ∧ keyOf k = m.key ∧ k.length.val ≤ 255) :
    ∃ x, server.notice.Server.decline inst s r iface = ok x := by
  obtain ⟨k, hk, hkm, hkl⟩ := hkey
  unfold server.notice.Server.decline
  obtain ⟨nb, hnb⟩ : ∃ b, server.notice.Server.named inst s r = ok b :=
    ⟨_, named_spec inst hinv r⟩
  rw [hnb, bind_ok]
  cases nb
  swap
  · simp only [↓reduceIte]
    obtain ⟨o, ho⟩ : ∃ o, server.request.Address.valid r.requested = ok o := by
      cases r.requested <;> simp [server.request.Address.valid]
    rw [ho, bind_ok]
    cases o with
    | none => exact ⟨_, rfl⟩
    | some a =>
      simp only
      obtain ⟨row, hrow, hrowl⟩ := client_row_lt inst laws hinv hreq iface hk hkm hkl
      obtain ⟨ns, hns, -⟩ := now_s_spec inst s
      obtain ⟨sd, backd, -, hsdmut, hviewd, -⟩ := lawful_view laws.declined s.arenas.declined
      have hdlen : s.declined_len.val ≤ sd.val.length := by
        have := hinv.dlen; rwa [hviewd] at this
      obtain ⟨o1, s1, hmark, -⟩ := mark_declined_spec sd s.declined_len a ns hdlen
      rw [hrow, bind_ok, hns, bind_ok, hsdmut, DhcpServerDraft.bind_ok₂, hmark,
        DhcpServerDraft.bind_ok₂]
      cases o1 with
      | none => exact ⟨_, rfl⟩
      | some n =>
        simp only
        cases row with
        | none => exact ⟨_, rfl⟩
        | some j =>
          simp only
          obtain ⟨sb, back, hsb, hmut, hview, -, -, -⟩ := bindings_view laws hinv
          have hjs : j.val < sb.val.length := by
            have := hinv.blen; rw [hview] at this; have := hrowl j rfl; omega
          rw [row_eq (sb := sb) { s with declined_len := n, arenas :=
            { s.arenas with declined := backd s1 } } hsb j hjs, bind_ok]
          split
          · rw [hmut, DhcpServerDraft.bind_ok₂]
            obtain ⟨⟨d, ib⟩, hidx, -, -⟩ := Library.ok_of_spec (Slice.index_mut_usize_spec sb j hjs)
            rw [hidx, DhcpServerDraft.bind_ok₂]
            exact ⟨_, rfl⟩
          · exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩

theorem release_total (laws : Laws inst) (config : server.config.Config)
    (s : server.Server M B O D J) (hinv : Inv inst config s) (r : server.request.Request)
    (m : Dhcp.Message) (iface : U32) (hreq : ReqOf r m)
    (hkey : ∃ k, server.request.Request.key r = ok k ∧ keyOf k = m.key ∧ k.length.val ≤ 255) :
    ∃ x, server.notice.Server.release inst s r iface = ok x := by
  obtain ⟨k, hk, hkm, hkl⟩ := hkey
  unfold server.notice.Server.release
  obtain ⟨nb, hnb⟩ : ∃ b, server.notice.Server.named inst s r = ok b :=
    ⟨_, named_spec inst hinv r⟩
  rw [hnb, bind_ok]
  cases nb
  swap
  · simp only [↓reduceIte]
    obtain ⟨row, hrow, hrowl⟩ := client_row_lt inst laws hinv hreq iface hk hkm hkl
    rw [hrow, bind_ok]
    cases row with
    | none => exact ⟨_, rfl⟩
    | some j =>
      simp only
      obtain ⟨sb, back, hsb, hmut, hview, -, -, -⟩ := bindings_view laws hinv
      have hjs : j.val < sb.val.length := by
        have := hinv.blen; rw [hview] at this; have := hrowl j rfl; omega
      rw [row_eq (sb := sb) _ hsb j hjs, bind_ok]
      split
      · exact ⟨_, rfl⟩
      · rw [hmut, DhcpServerDraft.bind_ok₂]
        obtain ⟨⟨d, ib⟩, hidx, -, -⟩ := Library.ok_of_spec (Slice.index_mut_usize_spec sb j hjs)
        rw [hidx, DhcpServerDraft.bind_ok₂]
        exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩

theorem inform_total (config : server.config.Config) (s : server.Server M B O D J)
    (hinv : Inv inst config s) (r : server.request.Request) (m : Dhcp.Message) (out : Slice U8)
    (hreq : ReqOf r m) (hroom : 548 ≤ out.val.length)
    (hkey : ∃ k, server.request.Request.key r = ok k ∧ keyOf k = m.key ∧ k.length.val ≤ 255)
    (hreqs : ∀ c, server.request.Request.requests r c = ok (m.requests (oct c))) :
    ∃ x, server.notice.Server.inform inst s r out = ok x := by
  obtain ⟨k, hk, hkm, hkl⟩ := hkey
  unfold server.notice.Server.inform
  split
  · exact ⟨_, rfl⟩
  · obtain ⟨po, hpo, hpov⟩ := pool_of_spec s.config.pools r.header.ciaddr
    rw [hpo, bind_ok]
    cases po with
    | none => exact ⟨_, rfl⟩
    | some p =>
      simp only
      have hp : p.val < s.config.pools.val.length := by
        obtain ⟨hp, -⟩ := hpov; exact hp
      have hprem : Prem s.config p k r m out :=
        ⟨by rw [hinv.cfg]; exact hinv.sound, hp, hreq, hkm, hkl, hreqs, hroom⟩
      obtain ⟨⟨o1, out1⟩, hpar⟩ := parameters_only_total hprem
      rw [hk, bind_ok, hpar, DhcpServerDraft.bind_ok₂]
      cases o1 with
      | none => exact ⟨_, rfl⟩
      | some p1 => exact ⟨_, rfl⟩

end DhcpServerTotalNotice
