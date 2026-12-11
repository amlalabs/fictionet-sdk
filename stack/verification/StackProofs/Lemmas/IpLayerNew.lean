import FictionetStack
import IpLayer.Effect.ArenasFit
import IpLayer.Effect.HostNew
import IpLayer.Effect.MemoryLayout
import IpLayer.Effect.New
import IpLayer.Lemmas.LimitsValid
import IpLayer.Lemmas.Reassemble.AllMarkedLoop
import IpLayer.Lemmas.Host.IsDirect4Loop
import StackProofs.Lemmas.EffectSupport
import StackProofs.Lemmas.Driven.IpMemory
import StackProofs.Effect.Stack.New

/-! # `ip_layer` on a configuration its limits suit

`ip_layer R MB mtu` computes its limits from the two arena sizes of the
stack's configuration (`MB / QUEUE` octets for each ICMP message, `data_in R
SLOTS` data octets for each reassembly slot) and calls `Ip::new`, which checks
them with `limits_valid`. When `limits_valid` accepts them at `mtu`, the
arenas fit the layout they ask for (`data_in` is the inverse of `slot_bytes`,
and `QUEUE` messages of `MB / QUEUE` octets fit in `MB`), so `Ip::new` makes
the layer, and the host's payload limits are `payload_limits mtu`
(`ip_layer_some_of_limits_valid`). When it refuses them, `ip_layer` answers
`none` (`ip_layer_none_of_limits_invalid`). -/

open Aeneas Aeneas.Std Result
open fictionet_stack

set_option autoImplicit false

namespace StackDifftest

private theorem usize_sat_sub_val (a b : Usize) :
    (core.num.Usize.saturating_sub a b).val = a.val - b.val := by
  change (max 0 (a.val - b.val)) % 2 ^ UScalarTy.Usize.numBits = _
  rw [Nat.zero_max, Nat.mod_eq_of_lt]
  have := a.hmax
  have := Nat.two_pow_pos UScalarTy.Usize.numBits
  scalar_tac

private theorem slice_fill_ok {α : Type} (inst : core.clone.Clone α)
    (hclone : ∀ v : α, inst.clone v = ok v) (s : Slice α) (v : α) :
    ∃ s', core.slice.Slice.fill inst s v = ok s' ∧ s'.length = s.length := by
  obtain ⟨s', hs', hl, _⟩ := ok_of_spec
    (core.slice.Slice.fill.spec inst s v (by rw [hclone v, WP.spec_ok]))
  exact ⟨s', hs', hl⟩

private theorem usize_mul_ok_val {x y z : Usize} (h : x * y = ok z) : z.val = x.val * y.val := by
  change UScalar.mul x y = ok z at h
  unfold UScalar.mul UScalar.tryMk UScalar.tryMkOpt at h
  split_ifs at h
  · simp [Result.ofOption] at h; rw [← h]; simp
  · simp [Result.ofOption] at h

private theorem usize_add_ok_val {x y z : Usize} (h : x + y = ok z) : z.val = x.val + y.val := by
  change UScalar.add x y = ok z at h
  unfold UScalar.add UScalar.tryMk UScalar.tryMkOpt at h
  split_ifs at h
  · simp [Result.ofOption] at h; rw [← h]; simp
  · simp [Result.ofOption] at h

/-- `payload_limits mtu` for an MTU a datagram's 16-bit Total Length can
carry: the link's MTU less the IPv4 header and less the IPv6 header. -/
theorem payload_limits_bounds (mtu : Usize) (hmax : mtu.val ≤ 65535) :
    ∃ p4 p6, fictionet_layer_ip.payload_limits mtu = ok (p4, p6) ∧
      p4.val = mtu.val - 20 ∧
      p6.val = mtu.val - 40 := by
  unfold fictionet_layer_ip.payload_limits
    fictionet_layer_ip.v4.HEADER fictionet_proto_ip.ipv4.HEADER_MIN
    fictionet_layer_ip.v6.HEADER fictionet_proto_ip.ipv6.HEADER
    fictionet_layer_ip.LENGTH_MAX
  have hsub4 : (core.num.Usize.saturating_sub mtu 20#usize).val = mtu.val - 20 := by
    rw [usize_sat_sub_val]; rfl
  have hsub6 : (core.num.Usize.saturating_sub mtu 40#usize).val = mtu.val - 40 := by
    rw [usize_sat_sub_val]; rfl
  have hlim4 : (65535#usize - 20#usize : Result Usize) = ok 65515#usize := by
    obtain ⟨d, hd, hdv⟩ := ok_of_spec (Usize.sub_spec (x := 65535#usize) (y := 20#usize) (by scalar_tac))
    rw [hd]; congr 1; scalar_tac
  have h65515 : (65515#usize : Usize).val = 65515 := rfl
  have hfour_val : (if core.num.Usize.saturating_sub mtu 20#usize < 65515#usize
      then core.num.Usize.saturating_sub mtu 20#usize else 65515#usize).val = mtu.val - 20 := by
    split_ifs with h
    · exact hsub4
    · have : 65515 ≤ (core.num.Usize.saturating_sub mtu 20#usize).val := by scalar_tac
      rw [h65515]; omega
  set four1 := if core.num.Usize.saturating_sub mtu 20#usize < 65515#usize
      then core.num.Usize.saturating_sub mtu 20#usize else 65515#usize
  set six := core.num.Usize.saturating_sub mtu 40#usize
  have hsix_lt : six < 65535#usize := by
    show six.val < (65535#usize : Usize).val
    rw [hsub6]; have : (65535#usize : Usize).val = 65535 := rfl; omega
  have hmax32 : (UScalar.cast UScalarTy.Usize core.num.U32.MAX : Usize).val = 4294967295 := by
    rw [UScalar.cast_val_eq]
    have h1 : core.num.U32.MAX.val = 4294967295 := rfl
    rw [h1]; exact Nat.mod_eq_of_lt (by scalar_tac)
  have hlen4 : fictionet_interface_datagrams.length four1 = ok (UScalar.cast .U32 four1) := by
    unfold fictionet_interface_datagrams.length
    have hnotgt : ¬ (four1 > UScalar.cast .Usize core.num.U32.MAX) := by
      show ¬ (four1.val > (UScalar.cast UScalarTy.Usize core.num.U32.MAX : Usize).val); omega
    simp only [lift, Std.bind_ok, hnotgt, ↓reduceIte]
  have hlen6 : fictionet_interface_datagrams.length six = ok (UScalar.cast .U32 six) := by
    unfold fictionet_interface_datagrams.length
    have hnotgt : ¬ (six > UScalar.cast .Usize core.num.U32.MAX) := by
      show ¬ (six.val > (UScalar.cast UScalarTy.Usize core.num.U32.MAX : Usize).val)
      rw [hmax32, hsub6]; omega
    simp only [lift, Std.bind_ok, hnotgt, ↓reduceIte]
  have hfour_if : (if core.num.Usize.saturating_sub mtu 20#usize < 65515#usize
      then ok (core.num.Usize.saturating_sub mtu 20#usize) else ok 65515#usize) = ok four1 := by
    dsimp only [four1]; split_ifs <;> rfl
  have h32 : 2 ^ UScalarTy.U32.numBits = 4294967296 := rfl
  refine ⟨UScalar.cast .U32 four1, UScalar.cast .U32 six, ?_, ?_, ?_⟩
  · simp only [lift, Std.bind_ok, hlim4, hfour_if, hlen4, hsix_lt, ↓reduceIte,
      hlen6]
  · rw [UScalar.cast_val_eq, hfour_val]
    exact Nat.mod_eq_of_lt (by omega)
  · rw [UScalar.cast_val_eq, hsub6]
    exact Nat.mod_eq_of_lt (by omega)

/-- What `data_in R SLOTS` answers: a multiple of eight, at most `DATA_MAX`,
and, when not zero, `SLOTS` slots of that many data octets fit in `R`
octets. -/
theorem data_in_slots_val (R data : Usize)
    (h : fictionet_layer_ip.memory.data_in R fictionet_layer_ip.reasm.SLOTS = ok data) :
    data.val % 8 = 0 ∧ data.val ≤ 65472 ∧
      (data.val ≠ 0 → 4 * IpLayerReassemble.slotBytesNat data.val ≤ R.val) := by
  have hS : fictionet_layer_ip.reasm.SLOTS = 4#usize := by
    unfold fictionet_layer_ip.reasm.SLOTS; rfl
  have hH : fictionet_layer_ip.reasm.HEAD = 128#usize := by
    unfold fictionet_layer_ip.reasm.HEAD; rfl
  have hD : fictionet_layer_ip.reasm.DATA_MAX = 65472#usize := by
    unfold fictionet_layer_ip.reasm.DATA_MAX; rfl
  unfold fictionet_layer_ip.memory.data_in at h
  rw [hS, hH, hD] at h
  simp only [show ¬ ((4#usize : Usize) = 0#usize) by decide, ↓reduceIte] at h
  obtain ⟨slot, hslot, hslotv⟩ := ok_of_spec (Usize.div_spec (x := R) (y := 4#usize) (by decide))
  rw [hslot, Std.bind_ok] at h
  have h4 : (4#usize : Usize).val = 4 := rfl
  rw [h4] at hslotv
  by_cases hsmall : slot ≤ 128#usize
  · simp only [hsmall, ↓reduceIte, Result.ok.injEq] at h
    subst h
    exact ⟨rfl, by decide, fun hne => absurd rfl hne⟩
  · simp only [hsmall, ↓reduceIte] at h
    have hsv : 128 < slot.val := by
      have : ¬ (slot.val ≤ (128#usize : Usize).val) := hsmall
      have h128 : (128#usize : Usize).val = 128 := rfl
      omega
    obtain ⟨i, hi, hiv⟩ := ok_of_spec (Usize.sub_spec (x := slot) (y := 128#usize) (by scalar_tac))
    rw [hi, Std.bind_ok] at h
    obtain ⟨i1, hi1, hi1v⟩ := ok_of_spec (Usize.div_spec (x := i) (y := 9#usize) (by decide))
    rw [hi1, Std.bind_ok] at h
    have h9 : (9#usize : Usize).val = 9 := rfl
    have h8 : (8#usize : Usize).val = 8 := rfl
    have h128 : (128#usize : Usize).val = 128 := rfl
    rw [h9] at hi1v
    replace hiv := hiv.1
    rw [h128] at hiv
    obtain ⟨d, hd, hdv⟩ := ok_of_spec (Usize.mul_spec (x := i1) (y := 8#usize) (by
      rw [h8, hi1v, hiv]; have := slot.hmax; scalar_tac))
    rw [hd, Std.bind_ok] at h
    rw [h8] at hdv
    have hR : 4 * slot.val ≤ R.val := by rw [hslotv]; omega
    by_cases hbig : d > 65472#usize
    · simp only [hbig, ↓reduceIte] at h
      have hdq : (65472#usize / 8#usize : Result Usize) = ok 8184#usize := by
        obtain ⟨q, hq, hqv⟩ := ok_of_spec (Usize.div_spec (x := 65472#usize) (y := 8#usize) (by decide))
        rw [hq]; congr 1; scalar_tac
      have hdm : (8184#usize * 8#usize : Result Usize) = ok 65472#usize := by
        obtain ⟨m, hm, hmv⟩ := ok_of_spec (Usize.mul_spec (x := 8184#usize) (y := 8#usize) (by scalar_tac))
        rw [hm]; congr 1; scalar_tac
      rw [hdq, Std.bind_ok, hdm, Result.ok.injEq] at h
      subst h
      have hdbig : 65472 < d.val := by
        have : d.val > (65472#usize : Usize).val := hbig
        have h65472 : (65472#usize : Usize).val = 65472 := rfl
        omega
      refine ⟨rfl, le_refl _, fun _ => ?_⟩
      unfold IpLayerReassemble.slotBytesNat IpLayerReassemble.ceilDiv8
      have h65472 : (65472#usize : Usize).val = 65472 := rfl
      rw [h65472]
      omega
    · simp only [hbig, ↓reduceIte, Result.ok.injEq] at h
      subst h
      have hdle : d.val ≤ 65472 := by
        have : ¬ (d.val > (65472#usize : Usize).val) := hbig
        have h65472 : (65472#usize : Usize).val = 65472 := rfl
        omega
      refine ⟨by omega, hdle, fun _ => ?_⟩
      unfold IpLayerReassemble.slotBytesNat IpLayerReassemble.ceilDiv8
      omega

private theorem len_repeat {α : Type} (n : Usize) (x : α) :
    Slice.len (Std.Array.repeat n x).to_slice = n := by
  apply UScalar.eq_of_val_eq
  simp [Slice.len, Std.Array.to_slice]

/-- `ip_layer R MB mtu` answers `none` when `limits_valid` refuses the limits
it computes from the configuration's arenas at `mtu`. -/
theorem ip_layer_none_of_limits_invalid (R MB mtu message data : Usize)
    (limits : fictionet_layer_ip.memory.Limits)
    (hmessage : MB / fictionet_layer_ip.icmp.QUEUE = ok message)
    (hdata : fictionet_layer_ip.memory.data_in R fictionet_layer_ip.reasm.SLOTS = ok data)
    (hlimits : fictionet_layer_ip.memory.Limits.new message data = ok limits)
    (hinvalid : fictionet_layer_ip.memory.limits_valid limits mtu = ok false) :
    ip_layer R MB mtu = ok none := by
  unfold ip_layer
  rw [hmessage, Std.bind_ok, hdata, Std.bind_ok, hlimits, Std.bind_ok]
  unfold fictionet_layer_ip.Config.new
  simp only [Std.bind_ok]
  exact IpEffect.ip_new_of_run _ _ _ _ _ (.invalid hinvalid)

/-- `ip_layer R MB mtu` makes the layer when `limits_valid` accepts the limits
it computes from the configuration's arenas at `mtu`; the host's payload
limits are `payload_limits mtu`. -/
theorem ip_layer_some_of_limits_valid (R MB mtu message data : Usize)
    (limits : fictionet_layer_ip.memory.Limits)
    (hmessage : MB / fictionet_layer_ip.icmp.QUEUE = ok message)
    (hdata : fictionet_layer_ip.memory.data_in R fictionet_layer_ip.reasm.SLOTS = ok data)
    (hlimits : fictionet_layer_ip.memory.Limits.new message data = ok limits)
    (hvalid : fictionet_layer_ip.memory.limits_valid limits mtu = ok true) :
    ∃ (ip : StackEffect.StackIp R MB) (p : U32 × U32),
      ip_layer R MB mtu = ok (some ip) ∧
      fictionet_layer_ip.payload_limits mtu = ok p ∧ ip.host.payload_max = p := by
  obtain ⟨half, need, dph, lok⟩ := IpLayerLimitsValid.limits_valid_true.mp hvalid
  obtain ⟨w, lrun⟩ := IpEffect.layout_to_run limits need lok.layoutCall
  have hlimits' := hlimits
  unfold fictionet_layer_ip.memory.Limits.new at hlimits'
  have hlimEq := (Result.ok_injective hlimits').symm
  obtain ⟨d8, dle, dfit⟩ := data_in_slots_val R data hdata
  -- the values the limits and the layout hold
  have hQ : fictionet_layer_ip.icmp.QUEUE = 2#usize := by
    unfold fictionet_layer_ip.icmp.QUEUE; rfl
  have hmsgv : message.val = MB.val / 2 := by
    rw [hQ] at hmessage
    obtain ⟨q, hq, hqv⟩ := ok_of_spec (Usize.div_spec (x := MB) (y := 2#usize) (by decide))
    rw [hq, Result.ok.injEq] at hmessage
    subst hmessage
    exact hqv
  have hlimDm : limits.data_max = data := by rw [hlimEq]
  have hlimSl : limits.slots = 4#usize := by
    rw [hlimEq]; unfold fictionet_layer_ip.reasm.SLOTS; rfl
  have hlimMs : limits.messages = 2#usize := by rw [hlimEq]; exact hQ
  have hlimMb : limits.message_bytes = message := by rw [hlimEq]
  have hcap : (IpEffect.cappedDataMax limits).val = data.val := by
    unfold IpEffect.cappedDataMax
    rw [IpEffect.reasm_DATA_MAX_eq, hlimDm]
    have h65472 : (65472#usize : Usize).val = 65472 := rfl
    have hnot : ¬ (data > 65472#usize) := by
      show ¬ (data.val > (65472#usize : Usize).val); omega
    simp only [hnot, ↓reduceIte]
  have hdmv : need.data_max.val = data.val := by
    rw [lrun.data_max_val, hcap]; omega
  have hhdr : fictionet_layer_ip.v4.HEADER = 20#usize := by
    unfold fictionet_layer_ip.v4.HEADER fictionet_proto_ip.ipv4.HEADER_MIN; rfl
  have hdphv : dph.val = need.data_max.val + 20 := by
    have := usize_add_ok_val lok.dataPlusHdrCall
    rw [hhdr] at this; exact this
  have hdata_pos : data.val ≠ 0 := by
    have := lok.dataFits; omega
  have hfitR := dfit hdata_pos
  obtain ⟨sb, hsb, hsbv⟩ := IpLayerReassemble.slot_bytes_spec need.data_max (by omega)
  rw [lrun.slotBytesCall, Result.ok.injEq] at hsb
  have hrbv : need.reassembly_bytes.val = 4 * IpLayerReassemble.slotBytesNat data.val := by
    rw [usize_mul_ok_val lrun.reassemblyBytesCall, hlimSl, hsb, hsbv, hdmv]; rfl
  have hmbv : need.messages_bytes.val = 2 * message.val := by
    rw [usize_mul_ok_val lrun.messagesBytesCall, hlimMs, hlimMb]; rfl
  have hmtu_hi : mtu.val ≤ 65535 := by
    have := lok.mtuHi
    have hL : fictionet_layer_ip.LENGTH_MAX = 65535#usize := by
      unfold fictionet_layer_ip.LENGTH_MAX; rfl
    rw [hL] at this; scalar_tac
  have hmb_hi : message.val ≤ 65535 := by
    have := lok.msgBytesHi
    have hL : fictionet_layer_ip.LENGTH_MAX = 65535#usize := by
      unfold fictionet_layer_ip.LENGTH_MAX; rfl
    rw [hL, hlimMb] at this; scalar_tac
  obtain ⟨p4, p6, hp, _, _⟩ := payload_limits_bounds mtu hmtu_hi
  -- the arenas fit the layout
  let mem := StackEffect.stackMem R MB
  let arenas := StackEffect.stackIpArenas R MB
  have hfit : fictionet_layer_ip.memory.Arenas.fit mem arenas need = ok true := by
    rw [IpEffect.arenas_fit_effect]
    refine .fits (s4 := arenas.addresses4.to_slice) (s6 := arenas.addresses6.to_slice)
      (r4 := arenas.routes4.to_slice) (r6 := arenas.routes6.to_slice)
      (sl := arenas.slots.to_slice) (re := arenas.reassembly.to_slice)
      (ms := arenas.messages.to_slice) (mb := arenas.message_bytes.to_slice)
      (p4 := arenas.path_mtu4.to_slice) (p6 := arenas.path_mtu6.to_slice)
      rfl ?_ rfl ?_ rfl ?_ rfl ?_ rfl ?_ rfl ?_ rfl ?_ rfl ?_ rfl ?_ rfl ?_
    · simp only [arenas, StackEffect.stackIpArenas, len_repeat, lrun.addresses4Eq, hlimEq]
      unfold fictionet_layer_ip.ADDRESSES; decide
    · simp only [arenas, StackEffect.stackIpArenas, len_repeat, lrun.addresses6Eq, hlimEq]
      unfold fictionet_layer_ip.ADDRESSES; decide
    · simp only [arenas, StackEffect.stackIpArenas, len_repeat, lrun.routes4Eq, hlimEq]
      unfold fictionet_layer_ip.routes.ROUTES; decide
    · simp only [arenas, StackEffect.stackIpArenas, len_repeat, lrun.routes6Eq, hlimEq]
      unfold fictionet_layer_ip.routes.ROUTES; decide
    · simp only [arenas, StackEffect.stackIpArenas, len_repeat, lrun.slotsEq, hlimSl]
      decide
    · simp only [arenas, StackEffect.stackIpArenas, len_repeat]
      show ¬ (R.val < need.reassembly_bytes.val)
      omega
    · simp only [arenas, StackEffect.stackIpArenas, len_repeat, lrun.messagesEq, hlimMs]
      decide
    · simp only [arenas, StackEffect.stackIpArenas, len_repeat]
      show ¬ (MB.val < need.messages_bytes.val)
      omega
    · simp only [arenas, StackEffect.stackIpArenas, len_repeat, lrun.pathMtuEntriesEq, hlimEq]
      unfold fictionet_layer_ip.PMTU4_SLOTS; decide
    · simp only [arenas, StackEffect.stackIpArenas, len_repeat, lrun.pathMtuEntriesEq, hlimEq]
      unfold fictionet_layer_ip.PMTU6_SLOTS; decide
  -- the ICMP ring
  obtain ⟨ms1, hfill_ms, _⟩ := slice_fill_ok fictionet_layer_ip.icmp.Message.Insts.CoreCloneClone
    (fun _ => rfl) arenas.messages.to_slice fictionet_layer_ip.icmp.NO_MESSAGE
  obtain ⟨a4_1, hfill_a4, _⟩ := slice_fill_ok fictionet_layer_ip.Cidr4.Insts.CoreCloneClone
    (fun _ => rfl) arenas.addresses4.to_slice fictionet_layer_ip.NO_CIDR4
  obtain ⟨a6_1, hfill_a6, _⟩ := slice_fill_ok fictionet_layer_ip.Cidr6.Insts.CoreCloneClone
    (fun _ => rfl) arenas.addresses6.to_slice fictionet_layer_ip.NO_CIDR6
  obtain ⟨r4_1, hfill_r4, _⟩ := slice_fill_ok fictionet_layer_ip.routes.Route4.Insts.CoreCloneClone
    (fun _ => rfl) arenas.routes4.to_slice fictionet_layer_ip.routes.NO_ROUTE4
  obtain ⟨r6_1, hfill_r6, _⟩ := slice_fill_ok fictionet_layer_ip.routes.Route6.Insts.CoreCloneClone
    (fun _ => rfl) arenas.routes6.to_slice fictionet_layer_ip.routes.NO_ROUTE6
  obtain ⟨pm4_1, hfill_pm4, _⟩ := slice_fill_ok fictionet_layer_ip.PathMtu4.Insts.CoreCloneClone
    (fun _ => rfl) arenas.path_mtu4.to_slice fictionet_layer_ip.NO_PMTU4
  obtain ⟨pm6_1, hfill_pm6, _⟩ := slice_fill_ok fictionet_layer_ip.Pmtu6.Insts.CoreCloneClone
    (fun _ => rfl) arenas.path_mtu6.to_slice fictionet_layer_ip.NO_PMTU6
  have hlim_new : fictionet_layer_ip.icmp.Limit.new = ok { tokens := 10#u64, last := 0#u64 } := by
    unfold fictionet_layer_ip.icmp.Limit.new fictionet_layer_ip.icmp.BURST; rfl
  let owed : fictionet_layer_ip.icmp.Icmp (IpArena R MB)
      (Std.Array fictionet_layer_ip.Cidr4 4#usize) (Std.Array fictionet_layer_ip.Cidr6 4#usize)
      (Std.Array fictionet_layer_ip.routes.Route4 8#usize) (Std.Array fictionet_layer_ip.routes.Route6 8#usize)
      (Std.Array fictionet_layer_ip.reasm.Slot 4#usize) (Std.Array U8 R)
      (Std.Array fictionet_layer_ip.icmp.Message 2#usize) (Std.Array U8 MB)
      (Std.Array fictionet_layer_ip.PathMtu4 61#usize) (Std.Array fictionet_layer_ip.Pmtu6 61#usize) :=
    { queue := Std.Array.from_slice arenas.messages ms1, bytes := arenas.message_bytes,
      count := need.messages, size := need.message_bytes, start := 0#usize, len := 0#usize }
  have howed_eq : fictionet_layer_ip.icmp.Icmp.new mem
      arenas.messages arenas.message_bytes need = ok owed := by
    unfold fictionet_layer_ip.icmp.Icmp.new
    change (do
      let (s, back) ← ok (arenas.messages.to_slice, fun s => Std.Array.from_slice arenas.messages s)
      let s1 ← core.slice.Slice.fill fictionet_layer_ip.icmp.Message.Insts.CoreCloneClone s fictionet_layer_ip.icmp.NO_MESSAGE
      ok { queue := back s1, bytes := arenas.message_bytes, count := need.messages,
           size := need.message_bytes, start := 0#usize, len := 0#usize }) = ok owed
    rw [bind_pair_ok rfl, hfill_ms, Std.bind_ok]
  -- the host
  let cfg : fictionet_layer_ip.Config :=
    { gateway4 := 0#u32, gateway6 := 0#u128, hop_limit := 64#u8, mtu,
      path_mtu_expiry_ms := (fictionet_layer_ip.PATH_MTU_EXPIRY_MS, fictionet_layer_ip.PATH_MTU_EXPIRY_MS),
      reassembly_timeout_ms := 60000#u64, any_ip := false, loopback := false }
  let h0 : fictionet_layer_ip.Host (IpArena R MB)
      (Std.Array fictionet_layer_ip.Cidr4 4#usize) (Std.Array fictionet_layer_ip.Cidr6 4#usize)
      (Std.Array fictionet_layer_ip.routes.Route4 8#usize) (Std.Array fictionet_layer_ip.routes.Route6 8#usize)
      (Std.Array fictionet_layer_ip.reasm.Slot 4#usize) (Std.Array U8 R)
      (Std.Array fictionet_layer_ip.icmp.Message 2#usize) (Std.Array U8 MB)
      (Std.Array fictionet_layer_ip.PathMtu4 61#usize) (Std.Array fictionet_layer_ip.Pmtu6 61#usize) :=
    { config := cfg
      v4 := Std.Array.from_slice arenas.addresses4 a4_1, v4_len := 0#usize
      v6 := Std.Array.from_slice arenas.addresses6 a6_1, v6_len := 0#usize
      last4 := (0#u32, none), last6 := (0#u128, 0#u128, none)
      limit := { tokens := 10#u64, last := 0#u64 }, limit4 := { tokens := 10#u64, last := 0#u64 }
      icmp := owed, payload_max := (p4, p6)
      routes4_len := 0#usize, routes6_len := 0#usize, now := 0#u64
      last4_until := core.num.U64.MAX, last6_until := core.num.U64.MAX
      routes4 := Std.Array.from_slice arenas.routes4 r4_1
      routes6 := Std.Array.from_slice arenas.routes6 r6_1
      want_wake := core.num.U64.MAX
      redirect4_src := 0#u32, redirect4_dst := 0#u32, redirect4_tos := 0#u8
      redirect4_set := false, redirect4_gw := 0#u32
      groups4_len := 0#usize, groups6_len := 0#usize
      groups4 := Std.Array.repeat 8#usize fictionet_layer_ip.multicast.NO_GROUP4
      groups6 := Std.Array.repeat 8#usize fictionet_layer_ip.multicast.NO_GROUP6
      pmtu6 := Std.Array.from_slice arenas.path_mtu6 pm6_1
      path_mtu_entries := (arenas.path_mtu4.to_slice.len, arenas.path_mtu6.to_slice.len)
      has_pmtu4 := false
      has_pmtu6 := false
      link_mtu6 := 0#u32, acquiring4 := .No
      pmtu4 := Std.Array.from_slice arenas.path_mtu4 pm4_1
      address_limits := (core.num.Usize.MAX, core.num.Usize.MAX)
      route_limits := (core.num.Usize.MAX, core.num.Usize.MAX) }
  have hhost_eq : fictionet_layer_ip.Host.new mem
      cfg arenas.addresses4 arenas.addresses6 arenas.routes4 arenas.routes6 owed
        (arenas.path_mtu4, arenas.path_mtu6) = ok h0 := by
    rw [IpEffect.host_new_eq]
    simp only [hlim_new, Std.bind_ok, cfg, hp]
    change (do
      let pmtu4Read ← ok arenas.path_mtu4.to_slice
      let pmtu6Read ← ok arenas.path_mtu6.to_slice
      let (s, b0) ← ok (arenas.addresses4.to_slice, fun s => Std.Array.from_slice arenas.addresses4 s)
      let s1 ← core.slice.Slice.fill fictionet_layer_ip.Cidr4.Insts.CoreCloneClone s fictionet_layer_ip.NO_CIDR4
      let (s2, b1) ← ok (arenas.addresses6.to_slice, fun s => Std.Array.from_slice arenas.addresses6 s)
      let s3 ← core.slice.Slice.fill fictionet_layer_ip.Cidr6.Insts.CoreCloneClone s2 fictionet_layer_ip.NO_CIDR6
      let (s4, b2) ← ok (arenas.routes4.to_slice, fun s => Std.Array.from_slice arenas.routes4 s)
      let s5 ← core.slice.Slice.fill fictionet_layer_ip.routes.Route4.Insts.CoreCloneClone s4 fictionet_layer_ip.routes.NO_ROUTE4
      let (s6, b3) ← ok (arenas.routes6.to_slice, fun s => Std.Array.from_slice arenas.routes6 s)
      let s7 ← core.slice.Slice.fill fictionet_layer_ip.routes.Route6.Insts.CoreCloneClone s6 fictionet_layer_ip.routes.NO_ROUTE6
      let (p4, b4) ← ok (arenas.path_mtu4.to_slice, fun s => Std.Array.from_slice arenas.path_mtu4 s)
      let filled4 ← core.slice.Slice.fill fictionet_layer_ip.PathMtu4.Insts.CoreCloneClone p4 fictionet_layer_ip.NO_PMTU4
      let (p6, b5) ← ok (arenas.path_mtu6.to_slice, fun s => Std.Array.from_slice arenas.path_mtu6 s)
      let filled6 ← core.slice.Slice.fill fictionet_layer_ip.Pmtu6.Insts.CoreCloneClone p6 fictionet_layer_ip.NO_PMTU6
      ok { h0 with
        v4 := b0 s1
        v6 := b1 s3
        routes4 := b2 s5
        routes6 := b3 s7
        path_mtu_entries := (pmtu4Read.len, pmtu6Read.len)
        pmtu4 := b4 filled4
        pmtu6 := b5 filled6 }) = ok h0
    rw [Std.bind_ok, Std.bind_ok, bind_pair_ok rfl, hfill_a4, Std.bind_ok, bind_pair_ok rfl, hfill_a6, Std.bind_ok,
      bind_pair_ok rfl, hfill_r4, Std.bind_ok, bind_pair_ok rfl, hfill_r6, Std.bind_ok,
      bind_pair_ok rfl, hfill_pm4, Std.bind_ok, bind_pair_ok rfl, hfill_pm6, Std.bind_ok]
  -- the reassembly table
  have hlaws := (StackDriven.ipMem_laws (R := R) (MB := MB))
  obtain ⟨r0, hr0⟩ := IpLayerReassemble.reasm_new_spec mem ⟨hlaws.lawSl, hlaws.lawRe⟩
    arenas.reassembly arenas.slots need (by omega) lrun.data_max_aligned
    ⟨arenas.slots.to_slice, rfl, by
      simp only [arenas, StackEffect.stackIpArenas, lrun.slotsEq, hlimSl]
      simp [Slice.length, Std.Array.to_slice]⟩
    ⟨arenas.reassembly.to_slice, rfl, by
      simp only [arenas, StackEffect.stackIpArenas, lrun.slotsEq, hlimSl]
      have : (Std.Array.repeat R (0#u8 : U8)).to_slice.length = R.val := by
        simp [Slice.length, Std.Array.to_slice]
      rw [this, hdmv]
      exact hfitR⟩
    (IpLayerHost.hostOf cfg [] [] [] [])
  let ip0 : StackEffect.StackIp R MB :=
    { host := { h0 with
        path_mtu_entries := need.path_mtu_entries
        address_limits := (need.addresses4, need.addresses6)
        route_limits := (need.routes4, need.routes6) }
      reasm := r0
      deferred_at := core.num.U64.MAX }
  refine ⟨ip0, (p4, p6), ?_, hp, rfl⟩
  unfold ip_layer
  rw [hmessage, Std.bind_ok, hdata, Std.bind_ok, hlimits, Std.bind_ok]
  unfold fictionet_layer_ip.Config.new
  simp only [Std.bind_ok]
  change fictionet_layer_ip.Ip.new mem cfg limits arenas = ok (some ip0)
  exact IpEffect.ip_new_of_run _ _ _ _ _
    (.created hvalid lok.layoutCall hfit howed_eq hhost_eq hr0.ok_eq rfl rfl rfl)

end StackDifftest
