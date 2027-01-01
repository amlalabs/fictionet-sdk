import UdpLayer.Effect.Call
import UdpLayer.Effect.Bind
import UdpLayer.Step.BindStep

/-! # Bind keeps `Sim`

`bind_sim_from_rows`: a bind is `rfc/udp`'s bind
rule, and keeps `Sim`; for port zero the ephemeral port it draws is the one
`rfc/udp`'s draw gives (`bind_ephemeral_sim`). -/

open Aeneas Aeneas.Std Result fictionet_layer_udp UdpLayerRfc UdpLayerTop
open Machines Machines.Calls
open fictionet_interface_datagrams_with_ports (BindRequest)

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace UdpLayerSim

variable {X M P R AD : Type} (mem : memory.Memory X M P R AD)

/-- Ephemeral bind (`req.port = 0`, RFC 6056 Algorithm 1) after address and
remote-port checks have passed. -/
private theorem bind_ephemeral_sim {facts : Udp.Host.Facts} {c : Cfg} (rules : LayerFactsOf c facts)
    (hM : Lawful mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst)
    (hRows : RowsOk mem.fictionet_corelayerRowsSelf_RowsSocketInst) {s : Udp X M P R AD} {q : Udp.Host.Run}
    {ups : List Up'} {n : Usize} (hs : Sim mem c s q ups n) {g : Nat → List Udp.Host.Taken}
    (rowView : RowsWithSends mem c s q ups n g) (req : BindRequest) (out : Slice U8) (zero : req.port = 0#u16)
    (held : ∀ a, (bindOf req).address = some a → a ∈ hostAddressesOf c)
    (remote : ∀ ra rp, (bindOf req).remote = some (ra, rp) →
      1 ≤ rp ∧ rp < 65536 ∧ ∀ la, (bindOf req).address = some la → la.sameFamily ra = true) :
    ∃ x s', Returns (Udp.bind_ephemeral mem s req) (x, s') (BindStep mem facts c s q ups n g req out (some x) s') := by
  obtain ⟨free, find, found⟩ := find_free_row_loop_spec (X := X) mem s.rows n (fun i =>
    let ⟨o, _, access⟩ := hRows.law.agree s.rows i; ⟨o, access.row⟩) hs.sockets.unbound_answers n.val 0#usize
    (by simp) (by simp)
  replace find : Udp.find_free_row mem s = ok free := by unfold Udp.find_free_row; simp [hs.count, find]
  cases free with
  | none =>
    exact ⟨_, s, by unfold Udp.bind_ephemeral; simp [find],
      .refused rules (told := .TableFull) rfl ⟨_, rfl, hs.places_le hRows fun j inside => found j (by simp) inside⟩ rfl rfl hs⟩
  | some F =>
    obtain ⟨_, _, free⟩ := found
    obtain ⟨rand, port, draw, select, selects, chosen⟩ := select_drawn hRows hs zero
    cases port with
    | none =>
      exact ⟨_, _, by unfold Udp.bind_ephemeral; simp [find, draw, lift, select], .no_port rules hs zero selects⟩
    | some port =>
      obtain ⟨named, apart⟩ := chosen port rfl
      obtain ⟨s', write⟩ := bind_drawn_step rules hM hRows hs rowView free zero named apart selects held remote
      refine ⟨_, s', ?_, write.after⟩
      unfold Udp.bind_ephemeral
      cases (bind_row_effect mem _ _ _ _ _).mp write.returns with
      | wrote row bind check => simp [find, draw, lift, select, row, bind, check]

/-- In a state that stands for a run, `bind`'s answer is one of its runs. -/
theorem bind_runs
    (hM : Lawful mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst) (hRows : RowsOk mem.fictionet_corelayerRowsSelf_RowsSocketInst)
    {c : Cfg} {s : Udp X M P R AD} {q : Udp.Host.Run} {ups : List Up'} {n : Usize} (hs : Sim mem c s q ups n)
    (req : fictionet_interface_datagrams_with_ports.BindRequest) : BindRun mem s req n (Udp.bind mem s req) :=
  bind_spec mem hRows s req hs.count hs.sockets.unbound_answers (fun a _ => ⟨_, UdpEffect.own_eq mem s hs.config.addresses a⟩)
    fun F s0 inside slot _ o s1 bound => by
      have tx := (hs.rows.choose_spec.1 F s0 inside slot).tx
      have same_ : s1.tx = s0.tx := by
        by_cases zero : req.port = 0#u16
        · obtain ⟨-, rfl⟩ := socket_bind_zero zero bound
          rfl
        · obtain ⟨-, rfl⟩ := Library.ok_pair_inj ((socket_bind_bound _ _ _ _ s0 req zero).symm.trans bound)
          rfl
      obtain ⟨s2, check, -⟩ := check_source_row _ _ _ _ hM hs.config.cfg_ok s1 (same_ ▸ tx)
        mem.AddressListInst s.addresses hs.config.addresses s.source4 s.source6 hs.config.source4 hs.config.source6
      exact ⟨s2, check⟩

/-- Any bind call (`admits := True`) is `rfc/udp`'s bind rule (`Step` on
`.bind`): refused for remote port zero (RFC 8085 5.1), for a local address not
belonging to the host (RFC 1122 4.1.5), for a family mismatch between local and
remote addresses, when every socket row is already bound (`TableFull`), when an
ephemeral bind finds no suitable port (`NoEphemeralPort`), or when an explicit
port overlaps an existing receive port (`InUse`); otherwise the receive port
created (ephemeral via RFC 6056 Algorithm 1 when `req.port = 0`, or explicit),
keeping `Sim`. -/
theorem bind_sim_from_rows {facts : Udp.Host.Facts} {c : Cfg} (rules : LayerFactsOf c facts)
    (hM : Lawful mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst)
    (hRows : RowsOk mem.fictionet_corelayerRowsSelf_RowsSocketInst) (hcfg : CfgOk c) {s : Udp X M P R AD}
    {q : Udp.Host.Run} {ups : List Up'} {n : Usize} (hs : Sim mem c s q ups n) (now : U64)
    {g : Nat → List Udp.Host.Taken} (rowView : RowsWithSends mem c s q ups n g) (req : BindRequest) (out : Slice U8) :
    ∃ x s', Returns (Udp.call mem s now (.Bind req) out) (x, s', out) (BindStep mem facts c s q ups n g req out x s') := by
  have hcall : ∀ {x s'}, Udp.bind mem s req = ok (x, s') → Udp.call mem s now (.Bind req) out = ok (some x, s', out) :=
    fun h => UdpEffect.call_bind now out h
  have owned := fun a => own_spec (X := X) mem hcfg hs.config.source4 hs.config.source6 hs.config.addresses a
  have run := bind_runs mem hM hRows hs req
  have held : BindAdmitted mem s req → ∀ a, (bindOf req).address = some a → a ∈ hostAddressesOf c := by
    intro admitted a address
    obtain ⟨la, asked, rfl⟩ := Option.map_eq_some_iff.1 address
    obtain ⟨b, own, iff⟩ := owned la
    exact iff.1 (Library.ok_inj (own.symm.trans (admitted.held la asked)))
  have remotes : BindAdmitted mem s req → ∀ ra rp, (bindOf req).remote = some (ra, rp) →
      1 ≤ rp ∧ rp < 65536 ∧ ∀ la, (bindOf req).address = some la → la.sameFamily ra = true := by
    intro admitted ra rp remote
    obtain ⟨⟨a, p⟩, peer, e⟩ := Option.map_eq_some_iff.1 remote
    cases e
    have some_ : p.val ≠ 0 := fun h => admitted.remote a p peer (UScalar.eq_of_val_eq h)
    refine ⟨by change 1 ≤ p.val; omega, by scalar_tac, fun la address => ?_⟩
    obtain ⟨la, asked, rfl⟩ := Option.map_eq_some_iff.1 address
    exact admitted.family la a p asked peer
  generalize called : Udp.bind mem s req = answer at run
  cases run with
  | port_zero ra remote =>
    exact ⟨_, s, hcall called, .refused rules rfl (.inr ⟨toAddress ra, by simp [bindOf, remoteOf, remote]⟩) rfl rfl hs⟩
  | not_local a address other =>
    obtain ⟨b, own, iff⟩ := owned a
    obtain rfl := Library.ok_inj (own.symm.trans other)
    exact ⟨_, s, hcall called,
      .refused rules rfl ⟨toAddress a, by simp [bindOf, address], fun h => by cases iff.2 h⟩ rfl rfl hs⟩
  | mismatch a ra rp address remote differ =>
    exact ⟨_, s, hcall called, .refused rules rfl (UdpClause.familyMismatch_iff.mpr ⟨toAddress a, toAddress ra, rp.val,
      { address := by simp [bindOf, address], remote := by simp [bindOf, remoteOf, remote], differ }⟩) rfl rfl hs⟩
  | ephemeral admitted zero =>
    obtain ⟨x, s', step⟩ := bind_ephemeral_sim mem rules hM hRows hs rowView req out zero (held admitted) (remotes admitted)
    exact ⟨some x, s', hcall (called.trans step.returns), step.after⟩
  | explicit admitted named scan =>
    cases scan with
    | clash j clash =>
      obtain ⟨_, below, ⟨sock, read, bound, overlaps⟩, refused⟩ := clash
      cases refused
      exact ⟨_, s, hcall called,
        .refused rules rfl ⟨portOfSock sock, (hs.ports _).2 ⟨j, sock, ⟨below, read, bound⟩, rfl⟩, overlaps⟩ rfl rfl hs⟩
    | full _ no_free refused =>
      cases refused
      exact ⟨_, s, hcall called, .refused rules rfl ⟨_, rfl, hs.places_le hRows no_free⟩ rfl rfl hs⟩
    | binds apart F w binds =>
      cases binds.result
      obtain ⟨s', write⟩ := bind_named_step rules hM hRows hs rowView (out := out) binds.free named
        (fun j inside => apart j (by simp) inside) (held admitted) (remotes admitted)
      obtain ⟨is, rfl⟩ := Library.ok_pair_inj (((bind_row_effect mem _ _ _ _ _).mpr
        (.wrote binds.row binds.bind binds.check)).symm.trans write.returns)
      exact ⟨_, _, hcall called, is ▸ write.after⟩

end UdpLayerSim
