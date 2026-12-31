import UdpLayer.Effect.BootstrapModeConfigured
import UdpLayer.Lemmas.Sim.New
import UdpLayer.Lemmas.Rfc.Notation
import UdpLayer.Lemmas.Rfc.SendQueue
import UdpLayer.Lemmas.Rfc.Sources
import UdpLayer.Top.SocketsMade
import UdpLayer.Top.UnboundRowStands
import UdpLayer.Record.Build.BootstrapMode

/-! # `Udp::new` starts in `Sim`

`new_sim`: any layer `Udp.new mem config host arenas = ok (some s₀)` builds over
lawful storage satisfies `CfgOk` and `Sim` for the configuration `c` read from
`(config, host, arenas)` alone. -/

open Aeneas Aeneas.Std Result fictionet_layer_udp UdpLayerRfc UdpQueue
open Machines Machines.Calls

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace UdpLayerSim

variable {X M P R AD : Type} (mem : memory.Memory X M P R AD)

/-- Any layer constructed by `Udp.new mem config host arenas = ok (some s₀)`
over lawful storage satisfies `CfgOk` and the initial simulation invariant `Sim`
for `c` determined purely from `(config, host, arenas)` (never naming `s₀`). -/
theorem new_sim
    (hRows : RowsOk mem.fictionet_corelayerRowsSelf_RowsSocketInst)
    (config : memory.Config) (host : memory.HostConfig) (arenas : memory.Arenas X M P R AD)
    (s₀ : Udp X M P R AD) {b : Bootstrap} (hBOOT : mem.BOOTSTRAP = ok b)
    (hnew : Udp.new mem config host arenas =
      ok (some s₀)) :
    let ad : UdpEffect.AddressLists :=
      { v4 := Udp.Host.readOr (mem.AddressListInst.ipv4 arenas.addresses) (Slice.new U32),
        v6 := Udp.Host.readOr (mem.AddressListInst.ipv6 arenas.addresses) (Slice.new U128),
        any_ip := Udp.Host.readOr (mem.AddressListInst.any_ip arenas.addresses) false }
    let c : Cfg :=
          { s4 := Udp.Host.readOr (source4_of mem.AddressListInst host.source4 arenas.addresses)
              host.source4,
            s6 := host.source6,
            z4 := host.size4_max,
            z6 := host.size6_max,
            ephemeralKey := host.ephemeral_key,
            addrs := ad,
            boot := b }
    ∃ n, CfgOk c ∧
      Sim mem c s₀ { host := { ports := [] }, sockets := UdpLayerTop.socketsMade mem arenas.rows } [] n ∧
      UdpEffect.ReadsAs mem.AddressListInst arenas.addresses ad := by
  dsimp only
  obtain ⟨b', ad, n, takes, state⟩ := new_start mem hnew
  obtain rfl := Library.ok_inj (hBOOT.symm.trans takes.mode)
  have hs4_ok := takes.source4
  have hs6_ok := takes.source6
  have had := takes.addresses
  have hbgv := anyGroupOf_false ad takes.no_group
  have hadOf : ({ v4 := Udp.Host.readOr (mem.AddressListInst.ipv4 arenas.addresses) (Slice.new U32)
                  v6 := Udp.Host.readOr (mem.AddressListInst.ipv6 arenas.addresses) (Slice.new U128)
                  any_ip := Udp.Host.readOr (mem.AddressListInst.any_ip arenas.addresses) false } :
        UdpEffect.AddressLists) = ad := by
    rw [Udp.Host.readOr_ok _ had.ipv4, Udp.Host.readOr_ok _ had.ipv6, Udp.Host.readOr_ok _ had.any_ip]
  have hi4 := UdpEffect.source4_of_eq had host.source4
  have hi4a := (source4Of_spec host.source4 ad).1
  have hi4b := (source4Of_spec host.source4 ad).2
  set i4 := UdpEffect.source4Of host.source4 ad with hi4def
  have hs4Of : Udp.Host.readOr (source4_of mem.AddressListInst host.source4 arenas.addresses)
      host.source4 = i4 :=
    Udp.Host.readOr_ok _ hi4
  rw [hadOf, hs4Of]
  set c : Cfg :=
        { s4 := i4,
          s6 := host.source6,
          z4 := host.size4_max,
          z6 := host.size6_max,
          ephemeralKey := host.ephemeral_key,
          addrs := ad,
          boot := b }
    with hcdef
  have hi4ok : i4 ≠ 0#u32 → group4 i4 = ok false := by
    intro hne
    by_cases hh : host.source4 = 0#u32
    · exact (hi4b hh).1 hne
    · rw [hi4a hh]; exact hs4_ok hh
  have hv4 : i4 = 0#u32 → ∀ x ∈ ad.v4.val, x = 0#u32 := by
    intro h0 x hx
    have hh : host.source4 = 0#u32 := by
      by_contra hh; exact absurd (hi4a hh ▸ h0) hh
    rcases (hi4b hh).2 h0 x hx with h | h
    · exact h
    · rw [hbgv.1 x hx, Result.ok.injEq] at h; cases h
  have hcfgok : CfgOk c :=
    { s4_not_group := hi4ok, s6_not_group := hs6_ok,
      addrs4 := fun x hx => ⟨hbgv.1 x hx, fun h0 => hv4 h0 x hx⟩,
      addrs6_not_group := hbgv.2 }
  have hrows := state.rows hRows
  have was := @NewState.row_was (state := state) (takes := takes) (laws := hRows)
  have off : ∀ i sock, mem.fictionet_corelayerRowsSelf_RowsSocketInst.row s₀.rows i = ok (some sock) →
      sock.port = 0#u16 ∧ sock.bootstrap = .Off ∧ sock.waiting = 0#usize := fun i sock read => by
    obtain ⟨_, _, _, _, rfl, _⟩ := was read
    exact ⟨rfl, rfl, rfl⟩
  have none_bound : ∀ i sock, ¬ BoundAt mem s₀.rows n i sock := fun i sock at_ => at_.bound (off i sock at_.row).1
  have hfields := state.fields
  clear hnew state
  generalize s₀.rows = rows' at hrows hfields was off none_bound
  subst hfields
  refine ⟨n, hcfgok, ?_, had⟩
  -- `new` builds `Sim` from nothing: no earlier `Sim` to frame from, so every field is given.
  exact
    { config :=
        { source4 := rfl, source6 := rfl, size4_max := rfl, size6_max := rfl, addresses := had
          cfg_ok := hcfgok }
      ephemeral := ⟨rfl, rfl⟩
      count := hrows.count
      sockets :=
        { socket := fun {i sock} read => by
            obtain ⟨_, _, inside, given, rfl, reads, fit⟩ := was read
            exact ⟨_, UdpLayerTop.socketsMade_get takes.count inside given reads.rx_payload, .of_fit reads.cleared fit rfl⟩
          none := fun {i} read => by
            refine List.getElem?_eq_none (Nat.le_of_not_lt fun inside => ?_)
            rw [UdpLayerTop.socketsMade_length takes.count] at inside
            obtain ⟨old, _, given, _⟩ := takes.queues i inside
            cases Library.ok_inj (read.symm.trans ((hrows.closed i inside).2 old given)) }
      ports := fun p => ⟨by simp, fun ⟨i, sock, at_, _⟩ => (none_bound i sock at_).elim⟩
      nodup := List.nodup_nil
      apart := fun i _ sock _ inside _ read _ bound => (none_bound i sock ⟨inside, read, bound⟩).elim
      heldPorts := fun _ h => by cases h
      errs := rfl
      sentBound := by simp
      rows := ⟨fun _ => [], fun i sock _ read => by
          obtain ⟨_, _, _, _, rfl, reads, fit⟩ := was read
          exact .closed reads ⟨fit.entries_half, fit.entries ▸ fit.entries_half⟩
            ⟨fit.octets_half, fit.octets ▸ fit.octets_half⟩ rfl, fun _ _ _ => ⟨rfl, rfl⟩, by simp⟩
      far := fun _ _ => rfl
      boot :=
        { mode := hBOOT
          ports := fun p => ⟨by simp, fun ⟨i, sock, at_, _⟩ => (none_bound i sock ⟨at_.lt, at_.row, at_.bound⟩).elim⟩
          acquiring := fun i sock _ read holds => by rw [(off i sock read).2.1] at holds; cases holds }
      bootstrapMode := rfl
      waits := fun _ i sock _ read => (off i sock read).2.2 }

end UdpLayerSim
