import UdpLayer.Effect.BootstrapModeConfigured
import UdpLayer.Lemmas.Sim.New
import UdpLayer.Lemmas.Rfc.Notation
import UdpLayer.Lemmas.Rfc.SendQueue
import UdpLayer.Lemmas.Rfc.Sources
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

/-- A layer `Udp.new` builds has `any_ip` off: it refuses addresses that have
it on. A later change of the host's addresses may turn it on. -/
theorem new_any_ip_off
    (config : memory.Config) (host : memory.HostConfig) (arenas : memory.Arenas X M P R AD)
    (s₀ : Udp X M P R AD) (hnew : Udp.new mem config host arenas = ok (some s₀)) :
    Udp.Host.readOr (mem.AddressListInst.any_ip arenas.addresses) false = false := by
  obtain ⟨_, _, _, takes, _⟩ := new_start mem hnew
  rw [Udp.Host.readOr_ok _ takes.addresses.any_ip, takes.any_ip]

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
            cap := config.payload_bytes.val,
            ephemeralKey := host.ephemeral_key,
            slotCount := Udp.Host.udpSlotCount mem.fictionet_corelayerRowsSelf_RowsSocketInst arenas.rows,
            addrs := ad,
            boot := b }
    ∃ n, CfgOk c ∧
      Sim mem c s₀ { host := { ports := [] }, sending := [], errors := [] } [] n ∧
      UdpEffect.ReadsAs mem.AddressListInst arenas.addresses ad ∧
      ∀ i sock, i.val < n.val →
        mem.fictionet_corelayerRowsSelf_RowsSocketInst.row s₀.rows i = ok (some sock) →
        sock.wait_v6 = .None := by
  dsimp only
  obtain ⟨b', ad, n, takes, state⟩ := new_start mem hnew
  obtain rfl := Library.ok_inj (hBOOT.symm.trans takes.mode)
  have hent_pos : 0 < config.entries.val := Nat.pos_of_ne_zero fun h0 =>
    takes.entries (UScalar.eq_of_val_eq h0)
  have hmin_cap := takes.payload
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
          cap := config.payload_bytes.val,
          ephemeralKey := host.ephemeral_key,
          slotCount := Udp.Host.udpSlotCount mem.fictionet_corelayerRowsSelf_RowsSocketInst arenas.rows,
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
    { min_receive_buffer := hmin_cap, s4_not_group := hi4ok, s6_not_group := hs6_ok,
      addrs4 := fun x hx => ⟨hbgv.1 x hx, fun h0 => hv4 h0 x hx⟩,
      addrs6_not_group := hbgv.2 }
  have hrows := state.rows hRows
  have hfields := state.fields
  clear hnew state
  generalize s₀.rows = rows' at hrows hfields
  subst hfields
  have hcnt' := hrows.count
  have hslots' := hrows.slots
  have hpost := hrows.closed
  have ready : ∀ i sock, i.val < n.val →
      mem.fictionet_corelayerRowsSelf_RowsSocketInst.row rows' i = ok (some sock) →
      sock.wait_v6 = .None := by
    intro i sock inside slot
    obtain ⟨old, _, access⟩ := hRows.law.agree arenas.rows i
    obtain ⟨absent, reset⟩ := hpost i inside
    cases old with
    | none =>
      rw [absent access.row] at slot
      cases Library.ok_inj slot
    | some old =>
      have resetRow := Option.some.inj (Library.ok_inj ((reset old access.row).symm.trans slot))
      rw [← resetRow]
  refine ⟨n, hcfgok, ?_, had, ready⟩
  -- `new` builds `Sim` from nothing: no earlier `Sim` to frame from, so every field is given.
  refine
    { config :=
        { source4 := rfl, source6 := rfl, size4_max := rfl, size6_max := rfl, addresses := had
          send_error := Or.inl rfl, cfg_ok := hcfgok }
      ephemeral := ⟨rfl, rfl⟩
      count := hcnt'
      slots := hslots'
      ports := ?_
      nodup := List.nodup_nil
      apart := ?_
      heldPorts := fun _ h => by cases h
      errs := rfl
      sentBound := by simp
      rows := ?_
      far := fun _ _ => rfl
      boot := { mode := hBOOT, ports := ?_, acquiring := ?_ }
      bootstrapMode := rfl }
  · intro p
    simp only [List.not_mem_nil, false_iff, not_exists, not_and]
    intro i sock ⟨hi, hsi, hp0⟩
    have ⟨hpN, hpS⟩ := hpost i hi
    obtain ⟨o, _, hrowAt⟩ := hRows.law.agree arenas.rows i
    have hro := hrowAt.row
    rcases o with _ | sock0
    · rw [hpN hro] at hsi; simp at hsi
    · rw [hpS sock0 hro, Result.ok.injEq, Option.some.injEq] at hsi
      rw [← hsi] at hp0; exact absurd rfl hp0
  · intro i _ si _ hi _ hsi _ hpi
    have ⟨hpN, hpS⟩ := hpost i hi
    obtain ⟨o, _, hrowAt⟩ := hRows.law.agree arenas.rows i
    have hro := hrowAt.row
    rcases o with _ | sock0
    · rw [hpN hro] at hsi; simp at hsi
    · rw [hpS sock0 hro, Result.ok.injEq, Option.some.injEq] at hsi
      rw [← hsi] at hpi; exact absurd rfl hpi
  · refine ⟨fun _ => [], fun i sock hi hsi => ?_, fun _ _ _ => ⟨rfl, rfl⟩, by simp⟩
    have ⟨hpN, hpS⟩ := hpost i hi
    obtain ⟨o, _, hrowAt⟩ := hRows.law.agree arenas.rows i
    have hro := hrowAt.row
    rcases o with _ | sock0
    · rw [hpN hro] at hsi; simp at hsi
    · rw [hpS sock0 hro, Result.ok.injEq, Option.some.injEq] at hsi
      subst hsi
      obtain ⟨qs, hqf⟩ := takes.queues i sock0 hi hro
      have hrxm := hqf.rx_meta
      have hrxp := hqf.rx_payload
      have htxm := hqf.tx_meta
      have htxp := hqf.tx_payload
      have h1 := hqf.rx_entries
      have h2 := hqf.rx_meta_half
      have h3 := hqf.tx_entries
      have h4 := hqf.tx_meta_half
      have h5 := hqf.rx_bytes
      have h6 := hqf.rx_payload_half
      have h7 := hqf.tx_bytes
      have h8 := hqf.tx_payload_half
      have hpay_pos : 0 < config.payload_bytes.val := by
        have : Udp.Host.minReceiveBuffer false = 1452 := rfl
        omega
      refine
        { handle := by simp [handlePort]
          rx :=
            ⟨[], qs.rxm, qs.rxp,
              { view :=
                  { hmeta := hrxm
                    hpay := hrxp
                    entries := by omega
                    len := by simp
                    room := by simp
                    start := by change 0 < qs.rxm.length; omega
                    slots := fun _ hk => by simp at hk
                    layout := by simp [UdpRing.Layout]
                    fitsP := by omega
                    fitsM := by omega }
                cap := h5.ge
                datagrams := fun _ h => by cases h
                unbound := fun _ => rfl
                held := fun h => absurd rfl h }⟩
          tx :=
            ⟨[], qs.txm, qs.txp,
              { view :=
                  { hmeta := htxm
                    hpay := htxp
                    entries := by omega
                    len := by simp
                    room := by simp
                    start := by change 0 < qs.txm.length; omega
                    slots := fun _ hk => by simp at hk
                    layout := by simp [UdpRing.Layout]
                    fitsP := by omega
                    fitsM := by omega }
                cap := h7.ge
                sends := .nil }⟩ }
  · intro p
    simp only [List.not_mem_nil, false_iff, not_exists, not_and]
    intro i sock hbat
    have hi := hbat.lt
    have hsi := hbat.row
    have hp0 := hbat.bound
    have ⟨hpN, hpS⟩ := hpost i hi
    obtain ⟨o, _, hrowAt⟩ := hRows.law.agree arenas.rows i
    have hro := hrowAt.row
    rcases o with _ | sock0
    · rw [hpN hro] at hsi; simp at hsi
    · rw [hpS sock0 hro, Result.ok.injEq, Option.some.injEq] at hsi
      rw [← hsi] at hp0; exact absurd rfl hp0
  · intro i sock hi hsi hb
    have ⟨hpN, hpS⟩ := hpost i hi
    obtain ⟨o, _, hrowAt⟩ := hRows.law.agree arenas.rows i
    have hro := hrowAt.row
    rcases o with _ | sock0
    · rw [hpN hro] at hsi; simp at hsi
    · rw [hpS sock0 hro, Result.ok.injEq, Option.some.injEq] at hsi
      rw [← hsi] at hb; cases hb

end UdpLayerSim
