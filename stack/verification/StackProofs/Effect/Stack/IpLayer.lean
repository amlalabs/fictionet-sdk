import LinkLayer.Effect.Prepare
import FictionetStack
import TcpLayer.Effect.Conn.Constants
import Link.Facts.Core
import Link.Facts.NdHost
import Ip.Facts.ProtoSpec
import IpLayer.Effect.ArenasFit
import IpLayer.Effect.HostNew
import IpLayer.Effect.MemoryLayout
import IpLayer.Effect.New
import StackProofs.Lemmas.IpInvCfgFrame
import IpLayer.Lemmas.Host.HostJoinGroup6
import IpLayer.Lemmas.V4.Refused
import IpLayer.Step.DropTo
import IpLayer.Step.Prepare
import IpLayer.Step.Send
import LinkLayer.Inv.State.Invariant
import LinkLayer.Inv.State.Memory
import LinkLayer.Inv.State.NewTick
import LinkLayer.Inv.State.Ring
import LinkLayer.Lemmas.Nd.Core.Apply6
import LinkLayer.Lemmas.Nd.Core.Apply6Failure
import LinkLayer.Lemmas.Nd.Core.Apply6Repair
import LinkLayer.Lemmas.Nd.Core.DadTimer
import LinkLayer.Lemmas.Nd.Core.DropOldest
import LinkLayer.Lemmas.Nd.Core.DropOwed
import LinkLayer.Lemmas.Nd.Core.ExpireAnycastOwed
import LinkLayer.Lemmas.Nd.Core.Lengths
import LinkLayer.Lemmas.Nd.Core.NeighbourTimer
import LinkLayer.Lemmas.Nd.Core.NextDue
import LinkLayer.Lemmas.Nd.Core.PruneOwed
import LinkLayer.Lemmas.Nd.Core.Query
import LinkLayer.Lemmas.Nd.Core.Router
import LinkLayer.Lemmas.Nd.Core.Schedule
import LinkLayer.Lemmas.Nd.Core.Sending6
import LinkLayer.Lemmas.Nd.Core.WithDest
import LinkLayer.Step.Nd.Core
import LinkLayer.Top.Nd.Bridge
import TcpProtoSpec
import StackProofs.Lemmas.EffectSupport

open Aeneas Aeneas.Std Result ControlFlow Error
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

private theorem div_ceil_1504_8 :
    core.num.Usize.div_ceil 1504#usize 8#usize = ok 188#usize := by
  obtain ⟨dc, hdc, hlo, hhi⟩ := ok_of_spec
    (core.num.Usize.div_ceil.spec_bounds 1504#usize 8#usize (by scalar_tac))
  have h1504 : (1504#usize).val = 1504 := rfl
  have h8 : (8#usize).val = 8 := rfl
  rw [h1504, h8] at hlo hhi
  have hdc_eq : dc = 188#usize := by scalar_tac
  rw [← hdc_eq]; exact hdc

private theorem slot_bytes_1504 :
    fictionet_layer_ip.reasm.slot_bytes 1504#usize = ok 1820#usize := by
  unfold fictionet_layer_ip.reasm.slot_bytes fictionet_layer_ip.reasm.HEAD
  have h1 : (128#usize + 1504#usize : Result Usize) = ok 1632#usize :=
    usize_add_eq 128#usize 1504#usize 1632#usize rfl
  have h2 : (1632#usize + 188#usize : Result Usize) = ok 1820#usize :=
    usize_add_eq 1632#usize 188#usize 1820#usize rfl
  rw [h1, Std.bind_ok, div_ceil_1504_8, Std.bind_ok, h2]

private theorem reasm_new_loop_ok :
    ∀ (k : Nat) (at_ : Usize) (octets : Std.Array U8 40940#usize),
      4 - at_.val ≤ k →
      ∃ octets',
        fictionet_layer_ip.reasm.Reassembly.new_loop
          IpArena.Insts.Fictionet_layer_ipMemoryMemoryArrayCidr44ArrayCidr64ArrayRoute48ArrayRoute68ArraySlot4ArrayU840940ArrayMessage2ArrayU83000ArrayPathMtu461ArrayPmtu661
          4#usize 1504#usize octets at_ = ok octets' := by
  intro k
  induction k with
  | zero =>
    intro at_ octets hle
    have hnot : ¬ (at_ < 4#usize) := by scalar_tac
    exact ⟨octets, by rw [fictionet_layer_ip.reasm.Reassembly.new_loop]; simp [hnot]⟩
  | succ m ih =>
    intro at_ octets hle
    by_cases hlt : at_ < 4#usize
    · have hat : at_.val < 4 := hlt
      obtain ⟨i3, hi3, hi3v⟩ := ok_of_spec (Usize.mul_spec (x := at_) (y := 1820#usize) (by scalar_tac))
      obtain ⟨i4, hi4, hi4v⟩ := ok_of_spec (Usize.add_spec (x := i3) (y := 128#usize) (by scalar_tac))
      obtain ⟨blk, hblk, hblkv⟩ := ok_of_spec (Usize.add_spec (x := i4) (y := 1504#usize) (by scalar_tac))
      obtain ⟨ed, hed, hedv⟩ := ok_of_spec (Usize.add_spec (x := blk) (y := 188#usize) (by scalar_tac))
      have hslen : octets.to_slice.length = 7280 := by
        simp [Std.Array.to_slice, octets.property]
      have hidx_ex : ∃ s1 iback,
          core.slice.index.Slice.index_mut (core.slice.index.SliceIndexRangeUsizeSlice U8)
            octets.to_slice { start := blk, «end» := ed } = ok (s1, iback) := by
        rw [Slice.index_mut_SliceIndexRangeUsizeSliceInst]
        obtain ⟨⟨s1, iback⟩, hok, _, _, _⟩ := ok_of_spec
          (core.slice.index.SliceIndexRangeUsizeSlice.index_mut.step_spec
            { start := blk, «end» := ed } octets.to_slice (by scalar_tac) (by rw [hslen]; scalar_tac))
        exact ⟨s1, iback, hok⟩
      obtain ⟨s1, iback, hidx⟩ := hidx_ex
      obtain ⟨s2, hfill, _⟩ := slice_fill_ok core.clone.CloneU8 (fun _ => rfl) s1 0#u8
      obtain ⟨at1, hat1, hat1v⟩ := ok_of_spec (Usize.add_spec (x := at_) (y := 1#usize) (by scalar_tac))
      obtain ⟨octets', hrec⟩ := ih at1 (Std.Array.from_slice octets (iback s2)) (by scalar_tac)
      refine ⟨octets', ?_⟩
      conv_lhs => rw [fictionet_layer_ip.reasm.Reassembly.new_loop]
      simp only [hlt, ↓reduceIte, slot_bytes_1504, Std.bind_ok, hi3,
        fictionet_layer_ip.reasm.HEAD, hi4, hblk, div_ceil_1504_8, hed]
      change (do
        let (s, back) ← ok (octets.to_slice, fun s => Std.Array.from_slice octets s)
        let (s1, iback) ← core.slice.index.Slice.index_mut
          (core.slice.index.SliceIndexRangeUsizeSlice U8) s { start := blk, «end» := ed }
        let s2 ← core.slice.Slice.fill core.clone.CloneU8 s1 0#u8
        let at1 ← at_ + 1#usize
        fictionet_layer_ip.reasm.Reassembly.new_loop
          IpArena.Insts.Fictionet_layer_ipMemoryMemoryArrayCidr44ArrayCidr64ArrayRoute48ArrayRoute68ArraySlot4ArrayU840940ArrayMessage2ArrayU83000ArrayPathMtu461ArrayPmtu661
          4#usize 1504#usize (back (iback s2)) at1) = ok octets'
      rw [bind_pair_ok rfl, bind_pair_ok hidx, hfill, Std.bind_ok, hat1, Std.bind_ok]
      exact hrec
    · exact ⟨octets, by conv_lhs => rw [fictionet_layer_ip.reasm.Reassembly.new_loop]; simp [hlt]⟩

private theorem payload_limits_bounds (mtu : Usize)
    (hmin : FictionetSpec.Ip.ipv6MinMtu ≤ mtu.val)
    (hmax : mtu.val ≤ 65535) :
    ∃ p4 p6, fictionet_layer_ip.payload_limits mtu = ok (p4, p6) ∧
      p4.val = mtu.val - 20 ∧
      p6.val = mtu.val - 40 := by
  have hmin' : 1280 ≤ mtu.val := hmin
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

/-- For every link MTU `mtu ∈ [FictionetSpec.Ip.ipv6MinMtu, 65535]`,
    `fictionet_stack.ip_layer mtu` succeeds with an `Ip` layer whose IPv6
    `payload_max.2` is the first-hop link MTU less the fixed header
    (`payload_max.2 + 40 = mtu`; RFC 8201 5.2: "Initially, the PMTU value for
    a path is assumed to be the (known) MTU of the first-hop link")
    and fits `conn.MSS_V6 + TcpProtoSpec.fixedHeaderLen`, and for
    `1500 ≤ mtu`, `payload_max.1` fits `conn.MSS_V4 + TcpProtoSpec.fixedHeaderLen`. -/
theorem tcp_mss_fits_ip_payload_max_rfc (mtu : Usize)
    (hmin : FictionetSpec.Ip.ipv6MinMtu ≤ mtu.val)
    (hmax : mtu.val ≤ 65535) :
    ∃ ip, fictionet_stack.ip_layer mtu = ok (some ip) ∧
      fictionet_layer_tcp.conn.MSS_V6.val + TcpProtoSpec.fixedHeaderLen ≤ ip.host.payload_max.2.val ∧
      ip.host.payload_max.2.val + 40 = mtu.val ∧
      (1500 ≤ mtu.val →
        fictionet_layer_tcp.conn.MSS_V4.val + TcpProtoSpec.fixedHeaderLen ≤ ip.host.payload_max.1.val) := by
  obtain ⟨p4, p6, hp, hp4, hp6⟩ := payload_limits_bounds mtu hmin hmax
  have hlim : fictionet_layer_ip.memory.Limits.new fictionet_layer_ip.icmp.MESSAGE_MAX REASSEMBLY_DATA =
      ok { addresses4 := 4#usize, addresses6 := 4#usize, routes4 := 8#usize, routes6 := 8#usize,
           slots := 4#usize, data_max := 1504#usize, messages := 2#usize, message_bytes := 1500#usize, path_mtu_entries := (61#usize, 61#usize) } := by
    unfold fictionet_layer_ip.memory.Limits.new fictionet_layer_ip.ADDRESSES
      fictionet_layer_ip.routes.ROUTES fictionet_layer_ip.reasm.SLOTS fictionet_layer_ip.icmp.QUEUE
      fictionet_layer_ip.icmp.MESSAGE_MAX REASSEMBLY_DATA
      fictionet_layer_ip.PMTU4_SLOTS fictionet_layer_ip.PMTU6_SLOTS
    rfl
  let need : fictionet_layer_ip.memory.Layout :=
    { addresses4 := 4#usize, addresses6 := 4#usize, routes4 := 8#usize, routes6 := 8#usize,
      slots := 4#usize, data_max := 1504#usize, reassembly_bytes := 40940#usize,
      messages := 2#usize, message_bytes := 1500#usize, messages_bytes := 3000#usize, path_mtu_entries := (61#usize, 61#usize) }
  have hlay : fictionet_layer_ip.memory.layout
      { addresses4 := 4#usize, addresses6 := 4#usize, routes4 := 8#usize, routes6 := 8#usize,
        slots := 4#usize, data_max := 1504#usize, messages := 2#usize, message_bytes := 1500#usize, path_mtu_entries := (61#usize, 61#usize) } =
      ok need := by
    have hdiv : (1504#usize / 8#usize : Result Usize) = ok 188#usize := by
      obtain ⟨q, hq, hqv⟩ := ok_of_spec (Usize.div_spec (x := 1504#usize) (y := 8#usize) (by scalar_tac))
      rw [hq]; congr 1; scalar_tac
    have hmul8 : (188#usize * 8#usize : Result Usize) = ok 1504#usize := by
      obtain ⟨m, hm, hmv⟩ := ok_of_spec (Usize.mul_spec (x := 188#usize) (y := 8#usize) (by scalar_tac))
      rw [hm]; congr 1; scalar_tac
    have h3 : (4#usize * 1820#usize : Result Usize) = ok 40940#usize := by
      obtain ⟨m, hm, hmv⟩ := ok_of_spec (Usize.mul_spec (x := 4#usize) (y := 1820#usize) (by scalar_tac))
      rw [hm]; congr 1; scalar_tac
    have h4 : (2#usize * 1500#usize : Result Usize) = ok 3000#usize := by
      obtain ⟨m, hm, hmv⟩ := ok_of_spec (Usize.mul_spec (x := 2#usize) (y := 1500#usize) (by scalar_tac))
      rw [hm]; congr 1; scalar_tac
    have hcapped : (IpEffect.cappedDataMax
        { addresses4 := 4#usize, addresses6 := 4#usize, routes4 := 8#usize, routes6 := 8#usize,
          slots := 4#usize, data_max := 1504#usize, messages := 2#usize,
          message_bytes := 1500#usize, path_mtu_entries := (61#usize, 61#usize) }) = 1504#usize := by
      unfold IpEffect.cappedDataMax
      rw [IpEffect.reasm_DATA_MAX_eq]
      simp only [show ¬ (1504#usize > 65472#usize) by decide, ↓reduceIte]
    rw [IpEffect.layout_effect]
    exact ⟨{ eighths := 188#usize, slotBytes := 1820#usize },
      { eighthsCall := by rw [hcapped]; exact hdiv
        dataMaxCall := hmul8
        slotBytesCall := slot_bytes_1504
        reassemblyBytesCall := h3
        messagesBytesCall := h4
        addresses4Eq := rfl
        addresses6Eq := rfl
        routes4Eq := rfl
        routes6Eq := rfl
        slotsEq := rfl
        messagesEq := rfl
        messageBytesEq := rfl
        pathMtuEntriesEq := rfl }⟩
  let arenas : fictionet_layer_ip.memory.Arenas IpArena
      (Std.Array fictionet_layer_ip.Cidr4 4#usize) (Std.Array fictionet_layer_ip.Cidr6 4#usize)
      (Std.Array fictionet_layer_ip.routes.Route4 8#usize) (Std.Array fictionet_layer_ip.routes.Route6 8#usize)
      (Std.Array fictionet_layer_ip.reasm.Slot 4#usize) (Std.Array U8 40940#usize)
      (Std.Array fictionet_layer_ip.icmp.Message 2#usize) (Std.Array U8 3000#usize) (Std.Array fictionet_layer_ip.PathMtu4 61#usize) (Std.Array fictionet_layer_ip.Pmtu6 61#usize) :=
    { addresses4 := Std.Array.repeat 4#usize fictionet_layer_ip.NO_CIDR4
      addresses6 := Std.Array.repeat 4#usize fictionet_layer_ip.NO_CIDR6
      routes4 := Std.Array.repeat 8#usize fictionet_layer_ip.routes.NO_ROUTE4
      routes6 := Std.Array.repeat 8#usize fictionet_layer_ip.routes.NO_ROUTE6
      slots := Std.Array.repeat 4#usize fictionet_layer_ip.reasm.FREE
      reassembly := Std.Array.repeat 40940#usize 0#u8
      messages := Std.Array.repeat 2#usize fictionet_layer_ip.icmp.NO_MESSAGE
      message_bytes := Std.Array.repeat 3000#usize 0#u8
      path_mtu4 := Std.Array.repeat 61#usize fictionet_layer_ip.NO_PMTU4
      path_mtu6 := Std.Array.repeat 61#usize fictionet_layer_ip.NO_PMTU6 }
  have hfit : fictionet_layer_ip.memory.Arenas.fit
      IpArena.Insts.Fictionet_layer_ipMemoryMemoryArrayCidr44ArrayCidr64ArrayRoute48ArrayRoute68ArraySlot4ArrayU840940ArrayMessage2ArrayU83000ArrayPathMtu461ArrayPmtu661
      arenas need = ok true := by
    have hlen : ∀ {α : Type} (n : Usize) (x : α),
        Slice.len (Std.Array.repeat n x).to_slice = n := fun n x => by
      apply UScalar.eq_of_val_eq
      simp [Slice.len, Std.Array.to_slice]
    rw [IpEffect.arenas_fit_effect]
    refine .fits (s4 := arenas.addresses4.to_slice) (s6 := arenas.addresses6.to_slice)
      (r4 := arenas.routes4.to_slice) (r6 := arenas.routes6.to_slice)
      (sl := arenas.slots.to_slice) (re := arenas.reassembly.to_slice)
      (ms := arenas.messages.to_slice) (mb := arenas.message_bytes.to_slice)
      (p4 := arenas.path_mtu4.to_slice) (p6 := arenas.path_mtu6.to_slice)
      rfl ?_ rfl ?_ rfl ?_ rfl ?_ rfl ?_ rfl ?_ rfl ?_ rfl ?_ rfl ?_ rfl ?_
    all_goals (simp only [arenas, need, hlen]; decide)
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
  obtain ⟨sl1, hfill_sl, _⟩ := slice_fill_ok fictionet_layer_ip.reasm.Slot.Insts.CoreCloneClone
    (fun _ => rfl) arenas.slots.to_slice fictionet_layer_ip.reasm.FREE
  obtain ⟨oct1, hloop_re⟩ := reasm_new_loop_ok 4 0#usize arenas.reassembly (by decide)
  have hlim_new : fictionet_layer_ip.icmp.Limit.new = ok { tokens := 10#u64, last := 0#u64 } := by
    unfold fictionet_layer_ip.icmp.Limit.new fictionet_layer_ip.icmp.BURST; rfl
  let owed : fictionet_layer_ip.icmp.Icmp IpArena
      (Std.Array fictionet_layer_ip.Cidr4 4#usize) (Std.Array fictionet_layer_ip.Cidr6 4#usize)
      (Std.Array fictionet_layer_ip.routes.Route4 8#usize) (Std.Array fictionet_layer_ip.routes.Route6 8#usize)
      (Std.Array fictionet_layer_ip.reasm.Slot 4#usize) (Std.Array U8 40940#usize)
      (Std.Array fictionet_layer_ip.icmp.Message 2#usize) (Std.Array U8 3000#usize) (Std.Array fictionet_layer_ip.PathMtu4 61#usize) (Std.Array fictionet_layer_ip.Pmtu6 61#usize) :=
    { queue := Std.Array.from_slice arenas.messages ms1, bytes := arenas.message_bytes,
      count := need.messages, size := need.message_bytes, start := 0#usize, len := 0#usize }
  have howed_eq : fictionet_layer_ip.icmp.Icmp.new
      IpArena.Insts.Fictionet_layer_ipMemoryMemoryArrayCidr44ArrayCidr64ArrayRoute48ArrayRoute68ArraySlot4ArrayU840940ArrayMessage2ArrayU83000ArrayPathMtu461ArrayPmtu661
      arenas.messages arenas.message_bytes need = ok owed := by
    unfold fictionet_layer_ip.icmp.Icmp.new
    change (do
      let (s, back) ← ok (arenas.messages.to_slice, fun s => Std.Array.from_slice arenas.messages s)
      let s1 ← core.slice.Slice.fill fictionet_layer_ip.icmp.Message.Insts.CoreCloneClone s fictionet_layer_ip.icmp.NO_MESSAGE
      ok { queue := back s1, bytes := arenas.message_bytes, count := need.messages,
           size := need.message_bytes, start := 0#usize, len := 0#usize }) = ok owed
    rw [bind_pair_ok rfl, hfill_ms, Std.bind_ok]
  let cfg : fictionet_layer_ip.Config :=
    { gateway4 := 0#u32, gateway6 := 0#u128, hop_limit := 64#u8, mtu,
      path_mtu_expiry_ms := (fictionet_layer_ip.PATH_MTU_EXPIRY_MS, fictionet_layer_ip.PATH_MTU_EXPIRY_MS),
      reassembly_timeout_ms := 60000#u64, any_ip := false, loopback := false }
  let h0 : fictionet_layer_ip.Host IpArena
      (Std.Array fictionet_layer_ip.Cidr4 4#usize) (Std.Array fictionet_layer_ip.Cidr6 4#usize)
      (Std.Array fictionet_layer_ip.routes.Route4 8#usize) (Std.Array fictionet_layer_ip.routes.Route6 8#usize)
      (Std.Array fictionet_layer_ip.reasm.Slot 4#usize) (Std.Array U8 40940#usize)
      (Std.Array fictionet_layer_ip.icmp.Message 2#usize) (Std.Array U8 3000#usize) (Std.Array fictionet_layer_ip.PathMtu4 61#usize) (Std.Array fictionet_layer_ip.Pmtu6 61#usize) :=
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
  have hhost_eq : fictionet_layer_ip.Host.new
      IpArena.Insts.Fictionet_layer_ipMemoryMemoryArrayCidr44ArrayCidr64ArrayRoute48ArrayRoute68ArraySlot4ArrayU840940ArrayMessage2ArrayU83000ArrayPathMtu461ArrayPmtu661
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
  let r0 : fictionet_layer_ip.reasm.Reassembly IpArena
      (Std.Array fictionet_layer_ip.Cidr4 4#usize) (Std.Array fictionet_layer_ip.Cidr6 4#usize)
      (Std.Array fictionet_layer_ip.routes.Route4 8#usize) (Std.Array fictionet_layer_ip.routes.Route6 8#usize)
      (Std.Array fictionet_layer_ip.reasm.Slot 4#usize) (Std.Array U8 40940#usize)
      (Std.Array fictionet_layer_ip.icmp.Message 2#usize) (Std.Array U8 3000#usize) (Std.Array fictionet_layer_ip.PathMtu4 61#usize) (Std.Array fictionet_layer_ip.Pmtu6 61#usize) :=
    { memory := oct1, slots := Std.Array.from_slice arenas.slots sl1, count := 4#usize,
      data_max := 1504#usize, holding := 4#usize, earliest := core.num.U64.MAX }
  have hreasm_eq : fictionet_layer_ip.reasm.Reassembly.new
      IpArena.Insts.Fictionet_layer_ipMemoryMemoryArrayCidr44ArrayCidr64ArrayRoute48ArrayRoute68ArraySlot4ArrayU840940ArrayMessage2ArrayU83000ArrayPathMtu461ArrayPmtu661
      arenas.reassembly arenas.slots need = ok r0 := by
    unfold fictionet_layer_ip.reasm.Reassembly.new
    change (do
      let (s, b0) ← ok (arenas.slots.to_slice, fun s => Std.Array.from_slice arenas.slots s)
      let s1 ← core.slice.Slice.fill fictionet_layer_ip.reasm.Slot.Insts.CoreCloneClone s fictionet_layer_ip.reasm.FREE
      let t ← fictionet_layer_ip.reasm.Reassembly.new_loop
        IpArena.Insts.Fictionet_layer_ipMemoryMemoryArrayCidr44ArrayCidr64ArrayRoute48ArrayRoute68ArraySlot4ArrayU840940ArrayMessage2ArrayU83000ArrayPathMtu461ArrayPmtu661
        4#usize 1504#usize arenas.reassembly 0#usize
      ok { memory := t, slots := b0 s1, count := 4#usize, data_max := 1504#usize,
           holding := 4#usize, earliest := core.num.U64.MAX }) = ok r0
    rw [bind_pair_ok rfl, hfill_sl, Std.bind_ok, hloop_re, Std.bind_ok]
  let ip0 : fictionet_layer_ip.Ip IpArena
      (Std.Array fictionet_layer_ip.Cidr4 4#usize) (Std.Array fictionet_layer_ip.Cidr6 4#usize)
      (Std.Array fictionet_layer_ip.routes.Route4 8#usize) (Std.Array fictionet_layer_ip.routes.Route6 8#usize)
      (Std.Array fictionet_layer_ip.reasm.Slot 4#usize) (Std.Array U8 40940#usize)
      (Std.Array fictionet_layer_ip.icmp.Message 2#usize) (Std.Array U8 3000#usize) (Std.Array fictionet_layer_ip.PathMtu4 61#usize) (Std.Array fictionet_layer_ip.Pmtu6 61#usize) :=
    { host := { h0 with
        path_mtu_entries := need.path_mtu_entries
        address_limits := (need.addresses4, need.addresses6)
        route_limits := (need.routes4, need.routes6) }
      reasm := r0
      deferred_at := core.num.U64.MAX }
  refine ⟨ip0, ?_, ?_, ?_, ?_⟩
  · unfold fictionet_stack.ip_layer fictionet_layer_ip.Config.new
    simp only [hlim, Std.bind_ok]
    change fictionet_layer_ip.Ip.new _ cfg _ arenas = ok (some ip0)
    rw [IpEffect.ip_new_eq, hlay, Std.bind_ok, hfit, Std.bind_ok]
    simp only [↓reduceIte]
    rw [howed_eq, Std.bind_ok, hhost_eq, Std.bind_ok, hreasm_eq, Std.bind_ok]
  · change fictionet_layer_tcp.conn.MSS_V6.val + TcpProtoSpec.fixedHeaderLen ≤ p6.val
    rw [hp6, fictionet_layer_tcp.conn.MSS_V6_val]
    unfold TcpProtoSpec.fixedHeaderLen
    have hmin' : 1280 ≤ mtu.val := hmin
    omega
  · change p6.val + 40 = mtu.val
    have hmin' : 1280 ≤ mtu.val := hmin
    omega
  · intro h1500
    change fictionet_layer_tcp.conn.MSS_V4.val + TcpProtoSpec.fixedHeaderLen ≤ p4.val
    rw [hp4, fictionet_layer_tcp.conn.MSS_V4_val]
    unfold TcpProtoSpec.fixedHeaderLen
    omega

end StackDifftest
