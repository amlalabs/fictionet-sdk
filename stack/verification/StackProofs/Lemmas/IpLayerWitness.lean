import FictionetStack
import IpLayer.Effect.MemoryLayout
import IpLayer.Lemmas.LimitsValid
import StackProofs.Lemmas.EffectSupport

/-! # A configuration `limits_valid` accepts

The stack's arenas for a 1500-octet link: 7172 octets of reassembly and 6000
of ICMP messages (`reassembly_arena(1500)` and `message_arena(1500)`, the
defaults). `ip_layer` computes from them 1500 octets for each ICMP message and
1480 data octets for each reassembly slot, and `limits_valid` accepts those
limits at an MTU of 1500. The acceptance file's witness for
`tcp_mss_fits_ip_payload_max_rfc` reads these facts. -/

open Aeneas Aeneas.Std Result

set_option autoImplicit false

namespace StackDifftest

theorem standard_message :
    (6000#usize : Usize) / fictionet_layer_ip.icmp.QUEUE = ok 1500#usize := by
  unfold fictionet_layer_ip.icmp.QUEUE fictionet_layer_ip.reasm.SLOTS
  obtain ⟨q, hq, hqv⟩ := ok_of_spec (Usize.div_spec (x := 6000#usize) (y := 4#usize) (by decide))
  rw [hq]; congr 1; scalar_tac

theorem standard_data :
    fictionet_layer_ip.memory.data_in 7172#usize fictionet_layer_ip.reasm.SLOTS = ok 1480#usize := by
  unfold fictionet_layer_ip.memory.data_in fictionet_layer_ip.reasm.SLOTS
    fictionet_layer_ip.reasm.HEAD fictionet_layer_ip.reasm.DATA_MAX
  have hslot : (7172#usize / 4#usize : Result Usize) = ok 1793#usize := by
    obtain ⟨q, hq, hqv⟩ := ok_of_spec (Usize.div_spec (x := 7172#usize) (y := 4#usize) (by decide))
    rw [hq]; congr 1; scalar_tac
  have hsub : (1793#usize - 128#usize : Result Usize) = ok 1665#usize := by
    obtain ⟨d, hd, hdv⟩ := ok_of_spec (Usize.sub_spec (x := 1793#usize) (y := 128#usize) (by scalar_tac))
    rw [hd]; congr 1; scalar_tac
  have hdiv : (1665#usize / 9#usize : Result Usize) = ok 185#usize := by
    obtain ⟨q, hq, hqv⟩ := ok_of_spec (Usize.div_spec (x := 1665#usize) (y := 9#usize) (by decide))
    rw [hq]; congr 1; scalar_tac
  have hmul : (185#usize * 8#usize : Result Usize) = ok 1480#usize := by
    obtain ⟨m, hm, hmv⟩ := ok_of_spec (Usize.mul_spec (x := 185#usize) (y := 8#usize) (by scalar_tac))
    rw [hm]; congr 1; scalar_tac
  simp only [show ¬ ((4#usize : Usize) = 0#usize) by decide, ↓reduceIte, hslot, Std.bind_ok,
    show ¬ ((1793#usize : Usize) ≤ 128#usize) by decide, hsub, hdiv, hmul,
    show ¬ ((1480#usize : Usize) > 65472#usize) by decide]

theorem standard_limits_valid :
    ∃ limits, fictionet_layer_ip.memory.Limits.new 1500#usize 1480#usize = ok limits ∧
      fictionet_layer_ip.memory.limits_valid limits 1500#usize = ok true := by
  refine ⟨_, rfl, ?_⟩
  let limits : fictionet_layer_ip.memory.Limits :=
    { addresses4 := fictionet_layer_ip.ADDRESSES, addresses6 := fictionet_layer_ip.ADDRESSES,
      routes4 := fictionet_layer_ip.routes.ROUTES, routes6 := fictionet_layer_ip.routes.ROUTES,
      path_mtu_entries := (fictionet_layer_ip.PMTU4_SLOTS, fictionet_layer_ip.PMTU6_SLOTS),
      slots := fictionet_layer_ip.reasm.SLOTS, data_max := 1480#usize,
      messages := fictionet_layer_ip.icmp.QUEUE, message_bytes := 1500#usize }
  change fictionet_layer_ip.memory.limits_valid limits 1500#usize = ok true
  have hS : fictionet_layer_ip.reasm.SLOTS = 4#usize := by
    unfold fictionet_layer_ip.reasm.SLOTS; rfl
  have hQ : fictionet_layer_ip.icmp.QUEUE = 4#usize := by
    unfold fictionet_layer_ip.icmp.QUEUE fictionet_layer_ip.reasm.SLOTS; rfl
  have hL : fictionet_layer_ip.LENGTH_MAX = 65535#usize := by
    unfold fictionet_layer_ip.LENGTH_MAX; rfl
  have hhdr : fictionet_layer_ip.v4.HEADER = 20#usize := by
    unfold fictionet_layer_ip.v4.HEADER fictionet_proto_ip.ipv4.HEADER_MIN; rfl
  -- the layout of these limits
  have hcap : IpEffect.cappedDataMax limits = 1480#usize := by
    unfold IpEffect.cappedDataMax
    rw [IpEffect.reasm_DATA_MAX_eq]
    simp only [limits, show ¬ ((1480#usize : Usize) > 65472#usize) by decide, ↓reduceIte]
  have hdiv : (1480#usize / 8#usize : Result Usize) = ok 185#usize := by
    obtain ⟨q, hq, hqv⟩ := ok_of_spec (Usize.div_spec (x := 1480#usize) (y := 8#usize) (by decide))
    rw [hq]; congr 1; scalar_tac
  have hmul8 : (185#usize * 8#usize : Result Usize) = ok 1480#usize := by
    obtain ⟨m, hm, hmv⟩ := ok_of_spec (Usize.mul_spec (x := 185#usize) (y := 8#usize) (by scalar_tac))
    rw [hm]; congr 1; scalar_tac
  have hceil : core.num.Usize.div_ceil 1480#usize 8#usize = ok 185#usize := by
    obtain ⟨dc, hdc, hlo, hhi⟩ := ok_of_spec
      (core.num.Usize.div_ceil.spec_bounds 1480#usize 8#usize (by scalar_tac))
    have h1480 : (1480#usize : Usize).val = 1480 := rfl
    have h8 : (8#usize : Usize).val = 8 := rfl
    rw [h1480, h8] at hlo hhi
    have hdc_eq : dc = 185#usize := by scalar_tac
    rw [← hdc_eq]; exact hdc
  have hslot : fictionet_layer_ip.reasm.slot_bytes 1480#usize = ok 1793#usize := by
    unfold fictionet_layer_ip.reasm.slot_bytes fictionet_layer_ip.reasm.HEAD
    have h1 : (128#usize + 1480#usize : Result Usize) = ok 1608#usize :=
      usize_add_eq 128#usize 1480#usize 1608#usize rfl
    have h2 : (1608#usize + 185#usize : Result Usize) = ok 1793#usize :=
      usize_add_eq 1608#usize 185#usize 1793#usize rfl
    rw [h1, Std.bind_ok, hceil, Std.bind_ok, h2]
  have hrb : (limits.slots * 1793#usize : Result Usize) = ok 7172#usize := by
    simp only [limits, hS]
    obtain ⟨m, hm, hmv⟩ := ok_of_spec (Usize.mul_spec (x := 4#usize) (y := 1793#usize) (by scalar_tac))
    rw [hm]; congr 1; scalar_tac
  have hmb : (limits.messages * limits.message_bytes : Result Usize) = ok 6000#usize := by
    simp only [limits, hQ]
    obtain ⟨m, hm, hmv⟩ := ok_of_spec (Usize.mul_spec (x := 4#usize) (y := 1500#usize) (by scalar_tac))
    rw [hm]; congr 1; scalar_tac
  let layout : fictionet_layer_ip.memory.Layout :=
    { addresses4 := limits.addresses4, addresses6 := limits.addresses6,
      routes4 := limits.routes4, routes6 := limits.routes6, slots := limits.slots,
      data_max := 1480#usize, reassembly_bytes := 7172#usize,
      messages := limits.messages, message_bytes := limits.message_bytes,
      messages_bytes := 6000#usize, path_mtu_entries := limits.path_mtu_entries }
  have hlay : fictionet_layer_ip.memory.layout limits = ok layout := by
    rw [IpEffect.layout_effect]
    exact ⟨{ eighths := 185#usize, slotBytes := 1793#usize },
      { eighthsCall := by rw [hcap]; exact hdiv
        dataMaxCall := hmul8
        slotBytesCall := hslot
        reassemblyBytesCall := hrb
        messagesBytesCall := hmb
        addresses4Eq := rfl
        addresses6Eq := rfl
        routes4Eq := rfl
        routes6Eq := rfl
        slotsEq := rfl
        messagesEq := rfl
        messageBytesEq := rfl
        pathMtuEntriesEq := rfl }⟩
  have hdp : (layout.data_max + fictionet_layer_ip.v4.HEADER : Result Usize) = ok 1500#usize := by
    rw [hhdr]; exact usize_add_eq 1480#usize 20#usize 1500#usize rfl
  obtain ⟨e, he, hev⟩ := IpLayerReassembles.emtu_r_val 1500#usize
  have hre : fictionet_layer_ip.memory.reassembles limits 1500#usize = ok true := by
    obtain ⟨d6, hd6, hd6v⟩ := IpLayerReassembles.data6_val 1500#usize
    rw [IpLayerReassembles.reassembles_of_layout hlay hdp he hd6]
    congr 1
    have hsl : (limits.slots != 0#usize) = true := by simp only [limits, hS]; decide
    have hge : (1500#usize : Usize) ≥ e := by
      have h1500 : (1500#usize : Usize).val = 1500 := rfl
      rw [h1500] at hev
      scalar_tac
    have h6 : layout.data_max ≥ d6 := by
      have h1500 : (1500#usize : Usize).val = 1500 := rfl
      rw [h1500] at hd6v
      have : d6.val = 1460 := by rw [hd6v]; decide
      have : layout.data_max.val = 1480 := rfl
      scalar_tac
    simp [hsl, hge, h6]
  obtain ⟨half, hhalf, hhalfv⟩ := ok_of_spec
    (Usize.div_spec (x := core.num.Usize.MAX) (y := 2#usize) (by decide))
  have hmaxU : core.num.Usize.MAX.val = Usize.max := by
    unfold core.num.Usize.MAX; simp only [UScalar.ofNatCore_val_eq]
  apply IpLayerLimitsValid.limits_valid_true.mpr
  refine ⟨half, layout, 1500#usize,
    { mtuHi := by rw [hL]; decide
      halfUsizeCall := hhalf
      messagesPos := by simp only [limits, hQ]; decide
      messagesBound := by
        simp only [limits, hQ]
        have h2 : (2#usize : Usize).val = 2 := rfl
        rw [h2, hmaxU] at hhalfv
        scalar_tac
      msgBytesLo := by simp only [limits]; decide
      msgBytesHi := by simp only [limits, hL]; decide
      reassemblesCall := hre
      layoutCall := hlay
      dataPlusHdrCall := hdp
      slotsPos := by simp only [limits, hS]; decide
      dataFits := by
        show max (1500#usize : Usize).val 576 ≤ (1500#usize : Usize).val
        decide
      data6Fits := by
        have : layout.data_max.val = 1480 := rfl
        rw [this]; decide }⟩

end StackDifftest
