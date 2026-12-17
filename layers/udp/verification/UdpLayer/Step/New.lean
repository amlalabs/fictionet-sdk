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
  unfold Udp.new at hnew
  split at hnew; · simp at hnew
  obtain ⟨_, -, hnew⟩ := bind_eq_ok hnew
  split at hnew; · simp at hnew
  obtain ⟨_, -, hnew⟩ := bind_eq_ok hnew
  split at hnew; · simp at hnew
  obtain ⟨_, -, hnew⟩ := bind_eq_ok hnew
  obtain ⟨bi, hbi, hnew⟩ := bind_eq_ok hnew
  rw [Udp.Host.readOr_ok _ hbi]
  cases bi with
  | true => simp at hnew
  | false => rfl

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
  unfold Udp.new at hnew
  split at hnew; · simp at hnew
  rename_i hcfg_ok
  simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hcfg_ok
  obtain ⟨hent_ne0, hpay_ge⟩ := hcfg_ok
  have hent_pos : 0 < config.entries.val := by
    by_contra h0
    exact hent_ne0 (UScalar.eq_of_val_eq (by show config.entries.val = 0; omega))
  have hmin_cap : Udp.Host.minReceiveBuffer false ≤ config.payload_bytes.val := by
    have hnot : ¬ config.payload_bytes.val < MIN_RECEIVE_BUFFER.val := hpay_ge
    have hmr : MIN_RECEIVE_BUFFER.val = 1452 := by unfold MIN_RECEIVE_BUFFER; rfl
    have hspec : Udp.Host.minReceiveBuffer false = 1452 := rfl
    omega
  obtain ⟨g4, hg4, -⟩ := group4_spec host.source4
  rw [hg4, bind_ok] at hnew
  split at hnew; · simp at hnew
  rename_i hg4_ok
  have hs4_ok : host.source4 ≠ 0#u32 → group4 host.source4 = ok false := by
    intro hne
    rw [hg4]
    cases g4 with
    | false => rfl
    | true =>
      exfalso; apply hg4_ok
      simp [hne]
  obtain ⟨g6, hg6, -⟩ := group6_spec host.source6
  rw [hg6, bind_ok] at hnew
  split at hnew; · simp at hnew
  rename_i hg6_ok
  have hs6_ok : host.source6 ≠ 0#u128 → group6 host.source6 = ok false := by
    intro hne
    rw [hg6]
    cases g6 with
    | false => rfl
    | true =>
      exfalso; apply hg6_ok
      simp [hne]
  obtain ⟨bg, hbg, hnew1⟩ := bind_eq_ok hnew
  obtain ⟨v4, v6, h4r, h6r⟩ := UdpEffect.any_group_ok hbg
  obtain ⟨bi, hbi, hnew⟩ := bind_eq_ok hnew1
  clear hnew1
  cases bi with
  | true => simp at hnew
  | false =>
  have had : UdpEffect.ReadsAs mem.AddressListInst arenas.addresses
      { v4 := v4, v6 := v6, any_ip := false } := ⟨h4r, h6r, hbi⟩
  rw [UdpEffect.any_group_eq had, Result.ok.injEq] at hbg
  subst hbg
  cases hg : UdpEffect.anyGroupOf { v4 := v4, v6 := v6, any_ip := false } with
  | true => simp [hg] at hnew
  | false =>
  simp only [hg, Bool.false_eq_true, Bool.false_or, Bool.or_false, ↓reduceIte] at hnew
  set ad : UdpEffect.AddressLists := { v4 := v4, v6 := v6, any_ip := false } with haddef
  have hbgv := anyGroupOf_false ad hg
  have hadOf : ({ v4 := Udp.Host.readOr (mem.AddressListInst.ipv4 arenas.addresses) (Slice.new U32)
                  v6 := Udp.Host.readOr (mem.AddressListInst.ipv6 arenas.addresses) (Slice.new U128)
                  any_ip := Udp.Host.readOr (mem.AddressListInst.any_ip arenas.addresses) false } :
        UdpEffect.AddressLists) = ad := by
    rw [Udp.Host.readOr_ok _ h4r, Udp.Host.readOr_ok _ h6r, Udp.Host.readOr_ok _ hbi]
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
  obtain ⟨need, hlay, hnew⟩ := bind_eq_ok hnew
  have hneed_fields : need.entries = config.entries ∧ need.payload_bytes = config.payload_bytes := by
    unfold memory.layout at hlay
    obtain ⟨i, -, hlay⟩ := bind_eq_ok hlay
    obtain ⟨i1, -, hlay⟩ := bind_eq_ok hlay
    obtain ⟨i2, -, hlay⟩ := bind_eq_ok hlay
    rw [Result.ok.injEq] at hlay
    rw [← hlay]; exact ⟨rfl, rfl⟩
  obtain ⟨n, hcnt, hnew⟩ := bind_eq_ok hnew
  split at hnew; · simp at hnew
  obtain ⟨b2, hqf, hnew⟩ := bind_eq_ok hnew
  cases b2 with
  | false => simp at hnew
  | true =>
    simp only [↓reduceIte] at hnew
    obtain ⟨half, hhalf, hhalfv⟩ := ok_of_spec (Usize.div_spec (x := core.num.Usize.MAX) (y := 2#usize) (by decide))
    have hhalf_le : half.val + half.val ≤ Usize.max := by
      have h2 : (2#usize).val = 2 := rfl
      have hm : (core.num.Usize.MAX).val = Usize.max := by scalar_tac
      rw [hhalfv, h2, hm]; omega
    unfold memory.queues_fit at hqf
    rw [hhalf, bind_ok, hcnt, bind_ok] at hqf
    have hfit := queues_fit_loop_spec mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst mem.fictionet_corelayerRowsSelf_RowsSocketInst arenas.rows need half n n.val 0#usize
      (by simp) (by simp) hqf
    obtain ⟨rows', hnl⟩ :=
      new_loop_spec (X := X) mem hRows n n.val 0#usize arenas.rows
        (by simp) (by simp) hcnt
    have hloop := hnl.loop
    have hcnt' := hnl.row_count
    have hslots' := hnl.slots
    have hpost := hnl.after
    rw [hloop, bind_ok, hi4, bind_ok] at hnew
    have mode : BootstrapMode.configured
        mem =
        ok (UdpBuild.bootstrapMode b) := by
      unfold BootstrapMode.configured
      change (mem.BOOTSTRAP >>= _) = _
      rw [hBOOT]
      simp only [Bind.bind, bind_ok]
    rw [mode, bind_ok, Result.ok.injEq, Option.some.injEq] at hnew
    subst hnew
    have ready : ∀ i sock, i.val < n.val →
        mem.fictionet_corelayerRowsSelf_RowsSocketInst.row rows' i = ok (some sock) →
        sock.wait_v6 = .None := by
      intro i sock inside slot
      obtain ⟨old, _, access⟩ := hRows.law.agree arenas.rows i
      obtain ⟨absent, reset⟩ := hpost i (by simp) inside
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
      have ⟨hpN, hpS⟩ := hpost i (by simp) hi
      obtain ⟨o, _, hrowAt⟩ := hRows.law.agree arenas.rows i
      have hro := hrowAt.row
      rcases o with _ | sock0
      · rw [hpN hro] at hsi; simp at hsi
      · rw [hpS sock0 hro, Result.ok.injEq, Option.some.injEq] at hsi
        rw [← hsi] at hp0; exact absurd rfl hp0
    · intro i _ si _ hi _ hsi _ hpi
      have ⟨hpN, hpS⟩ := hpost i (by simp) hi
      obtain ⟨o, _, hrowAt⟩ := hRows.law.agree arenas.rows i
      have hro := hrowAt.row
      rcases o with _ | sock0
      · rw [hpN hro] at hsi; simp at hsi
      · rw [hpS sock0 hro, Result.ok.injEq, Option.some.injEq] at hsi
        rw [← hsi] at hpi; exact absurd rfl hpi
    · refine ⟨fun _ => [], fun i sock hi hsi => ?_, fun _ _ _ => ⟨rfl, rfl⟩, by simp⟩
      have ⟨hpN, hpS⟩ := hpost i (by simp) hi
      obtain ⟨o, _, hrowAt⟩ := hRows.law.agree arenas.rows i
      have hro := hrowAt.row
      rcases o with _ | sock0
      · rw [hpN hro] at hsi; simp at hsi
      · rw [hpS sock0 hro, Result.ok.injEq, Option.some.injEq] at hsi
        subst hsi
        obtain ⟨qs, hqf⟩ := hfit i sock0 (by simp) hi hro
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
        rw [hneed_fields.1] at h1 h3
        rw [hneed_fields.2] at h5 h7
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
                  cap := h5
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
                  cap := h7
                  sends := .nil }⟩ }
    · intro p
      simp only [List.not_mem_nil, false_iff, not_exists, not_and]
      intro i sock hbat
      have hi := hbat.lt
      have hsi := hbat.row
      have hp0 := hbat.bound
      have ⟨hpN, hpS⟩ := hpost i (by simp) hi
      obtain ⟨o, _, hrowAt⟩ := hRows.law.agree arenas.rows i
      have hro := hrowAt.row
      rcases o with _ | sock0
      · rw [hpN hro] at hsi; simp at hsi
      · rw [hpS sock0 hro, Result.ok.injEq, Option.some.injEq] at hsi
        rw [← hsi] at hp0; exact absurd rfl hp0
    · intro i sock hi hsi hb
      have ⟨hpN, hpS⟩ := hpost i (by simp) hi
      obtain ⟨o, _, hrowAt⟩ := hRows.law.agree arenas.rows i
      have hro := hrowAt.row
      rcases o with _ | sock0
      · rw [hpN hro] at hsi; simp at hsi
      · rw [hpS sock0 hro, Result.ok.injEq, Option.some.injEq] at hsi
        rw [← hsi] at hb; cases hb

end UdpLayerSim
