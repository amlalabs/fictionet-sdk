import FictionetStack.Groups.ip_layer
import IpLayer.Top.ArenasFit
import IpLayer.Top.New
import IpLayer.Top.NewMakes
import StackProofs.Lemmas.ArenaData
import StackProofs.Lemmas.Driven.IpMemory
import StackProofs.Lemmas.EffectSupport

/-! # When `ip_layer` makes the IP layer

`ip_layer` asks IP for what the arenas hold. It makes the layer exactly at an MTU of 68 octets or more that the arenas
suit (`ArenasSuit`), and the host's payload limits are then `payload_limits mtu`. -/

open Aeneas Aeneas.Std Result
open _root_.Ip.Calls (IpMemory)
open _root_.Link.Calls (placesOf)
open fictionet_stack fictionet_layer_ip

set_option autoImplicit false

namespace StackDifftest

private theorem usize_sat_sub_val (a b : Usize) :
    (core.num.Usize.saturating_sub a b).val = a.val - b.val := by
  change (max 0 (a.val - b.val)) % 2 ^ UScalarTy.Usize.numBits = _
  rw [Nat.zero_max, Nat.mod_eq_of_lt]
  have := a.hmax
  have := Nat.two_pow_pos UScalarTy.Usize.numBits
  scalar_tac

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

/-- The settings `ip_layer` gives IP pass `config_valid` exactly when
`mtu` is at least `LINK_MTU_MIN`. -/
private theorem configValid_eq (mtu : Usize) (ipv4Key : Std.Array U8 32#usize) :
    fictionet_layer_ip.config_valid
      { gateway4 := 0#u32, gateway6 := 0#u128, hop_limit := 64#u8, mtu,
        path_mtu_expiry_ms := (fictionet_layer_ip.PATH_MTU_EXPIRY_MS, fictionet_layer_ip.PATH_MTU_EXPIRY_MS),
        reassembly_timeout_ms := 60000#u64, any_ip := false, loopback := false, ipv4_id_key := ipv4Key } =
      ok (decide (fictionet_layer_ip.LINK_MTU_MIN ≤ mtu)) := by
  obtain ⟨half, call, value⟩ := Library.ok_of_spec
    (U64.div_spec (x := core.num.U64.MAX) (y := 2#u64) (by decide))
  have max64 : core.num.U64.MAX.val = U64.max := by
    simp [core.num.U64.MAX, U64.max, U64.numBits]; rfl
  have big : 60000 ≤ half.val := by
    have : half.val = U64.max / 2 := by rw [value, max64]; rfl
    rw [this]; simp [U64.max, U64.numBits]
  unfold fictionet_layer_ip.config_valid fictionet_layer_ip.reassembly_timeout_valid
  rw [call]
  unfold fictionet_layer_ip.PATH_MTU_EXPIRY_MS fictionet_layer_ip.PATH_MTU_EXPIRY_MIN6_MS
  simp
  exact fun _ => big

/-- Four slots of the data that a memory's octets hold, and a place for one packet that stays inside the host, are in
those octets, if there is any data. -/
private theorem slots_held {arena : Nat} (any : IpEffect.dataIn arena ≠ 0) :
    5 * (128 + IpEffect.dataIn arena + (IpEffect.dataIn arena + 7) / 8) ≤ arena := by
  unfold IpEffect.dataIn at *
  omega

/-- The checks `Ip::new` makes of what `ip_layer` gives it: each answers, and all pass exactly when the arenas suit
the MTU. -/
private theorem ip_checks {im : IpMemory} (arenas : im.Arenas) (mtu : Usize) :
    ∃ octets places limits layout valid fits, im.reassemblyRef.as_ref arenas.reassembly = ok octets ∧
      im.messagesRef.as_ref arenas.messages = ok places ∧
      ip_limits (Slice.len octets) (Slice.len places) = ok limits ∧ memory.layout limits = ok layout ∧
      memory.limits_valid limits mtu = ok valid ∧ memory.Arenas.fit im.mem arenas layout = ok fits ∧
      (valid = true ∧ fits = true ↔ ArenasSuit arenas mtu.val) := by
  obtain ⟨octets, _, reassembly, _⟩ := im.reassemblyLaw arenas.reassembly
  obtain ⟨places, _, messages, _⟩ := im.messagesLaw arenas.messages
  obtain ⟨bytes, _, messageBytes, _⟩ := im.messageBytesLaw arenas.message_bytes
  obtain ⟨limits, limitsRun, asked⟩ := ip_limits_val arenas reassembly messages
  obtain ⟨valid, validRun, validIff⟩ := IpLayerLimitsValid.limits_valid_iff_suits mtu asked.slots
    (asked.data ▸ IpEffect.dataIn_whole _) (asked.data ▸ IpEffect.dataIn_le _)
  obtain ⟨layout, laid, sizes⟩ := IpLayerTop.layout_answers limits
  obtain ⟨fits, fitRun, fitIff⟩ := IpLayerTop.arenas_fit_answers (mem := im.mem) (arenas := arenas) layout
    rfl rfl rfl rfl rfl reassembly messages rfl messageBytes rfl rfl
  refine ⟨octets, places, limits, layout, valid, fits, reassembly, messages, limitsRun, laid, validRun, fitRun, ?_⟩
  have held : (placesOf im.reassemblyRef arenas.reassembly).length = octets.length := by simp [placesOf, reassembly]
  have waiting : (placesOf im.messagesRef arenas.messages).length = places.length := by simp [placesOf, messages]
  have replies : (placesOf im.messageBytesRef arenas.message_bytes).length = bytes.length := by
    simp [placesOf, messageBytes]
  have fit (room : IpLayerLimitsValid.RoomSuits (arenaData arenas) mtu.val) :
      fits = true ↔ ringOctets arenas < Usize.max ∧ (if im.grows then firstOctets arenas else ringOctets arenas) ≤ bytes.length := by
    have whole : arenaData arenas % 8 = 0 := IpEffect.dataIn_whole _
    have small : arenaData arenas ≤ 65536 := IpEffect.dataIn_le _
    have data : layout.data_max.val = arenaData arenas := by rw [sizes.data_max, asked.data]; omega
    have slots : 5 * (128 + arenaData arenas + (arenaData arenas + 7) / 8) ≤ octets.length :=
      (slots_held (by have := room.reassembled; unfold arenaData at this; omega)).trans_eq held
    have all : layout.messages_bytes.val = min (ringOctets arenas) Usize.max := by
      rw [sizes.messages_bytes, data, asked.messages, asked.slots]; rfl
    have first : layout.first_messages_bytes.val = min (firstOctets arenas) Usize.max := by
      rw [sizes.first_messages_bytes, data, asked.slots]; rfl
    have least : firstOctets arenas ≤ 7424 := by
      have : IpLayerQueue.errorLong (arenaData arenas + 40) ≤ 1280 := Nat.min_le_right _ _
      unfold firstOctets; omega
    have most : octets.length ≤ Usize.max := octets.property
    have wide : 400000 < Usize.max := by
      rcases System.Platform.numBits_eq with bits | bits <;> simp [Usize.max, Usize.numBits, bits]
    have most' : bytes.length ≤ Usize.max := bytes.property
    rw [fitIff, sizes.addresses4, sizes.addresses6, sizes.routes4, sizes.routes6, sizes.slots, sizes.path_mtu_entries,
      sizes.reassembly_bytes, sizes.messages, data, asked.addresses4,
      asked.addresses6, asked.routes4, asked.routes6, asked.slots, asked.paths, asked.messages]
    rw [show arenaMessages arenas = places.length from waiting, show (4#usize : Usize).val = 4 from rfl]
    by_cases grows : im.grows = true <;> simp only [grows, Bool.false_eq_true, ↓reduceIte, all, first] <;>
      exact ⟨fun ⟨_, _, _, _, _⟩ => ⟨by omega, by omega⟩,
        fun ⟨_, _⟩ => ⟨by simp, ⟨by omega, by omega⟩, Nat.le_refl _, by omega, by omega⟩⟩
  rw [validIff, asked.data, asked.messages]
  exact ⟨fun ⟨⟨⟨more, few⟩, room⟩, fitted⟩ => ⟨room, more, few, replies ▸ ((fit room).mp fitted).2, ((fit room).mp fitted).1⟩,
    fun suits => ⟨⟨⟨suits.more, suits.few⟩, suits.room⟩, (fit suits.room).mpr ⟨suits.counted, replies ▸ suits.octets⟩⟩⟩

/-- The checks that `Ip::new` makes of the limits `ip_layer` asks for and of the arenas pass exactly when the arenas suit
the MTU. -/
theorem ip_checks_pass_iff {im : IpMemory} (arenas : im.Arenas) (mtu : Usize) :
    (do
      let octets ← im.reassemblyRef.as_ref arenas.reassembly
      let places ← im.messagesRef.as_ref arenas.messages
      let limits ← ip_limits (Slice.len octets) (Slice.len places)
      let valid ← memory.limits_valid limits mtu
      let layout ← memory.layout limits
      let fits ← memory.Arenas.fit im.mem arenas layout
      ok (valid && fits)) = ok true ↔ ArenasSuit arenas mtu.val := by
  obtain ⟨_, _, _, _, _, _, octets, places, limits, laid, valid, fits, suits⟩ := ip_checks arenas mtu
  simp only [octets, places, limits, valid, laid, fits, Std.bind_ok, ok.injEq, Bool.and_eq_true, suits]

/-- `ip_layer` always answers, and makes the layer exactly at an MTU of 68 octets or more that the arenas suit. -/
theorem ip_layer_answers {im : IpMemory} (arenas : im.Arenas) (mtu : Usize) (ipv4Key : Std.Array U8 32#usize) :
    ∃ made, ip_layer im.mem arenas mtu ipv4Key = ok made ∧ (made.isSome ↔ 68 ≤ mtu.val ∧ ArenasSuit arenas mtu.val) ∧
      ∀ ip, made = some ip → payload_limits mtu = ok ip.host.payload_max := by
  obtain ⟨_, _, _, _, valid, fits, octets, places, limits, laid, validRun, fitRun, suits⟩ := ip_checks arenas mtu
  unfold ip_layer
  simp only [octets, places, limits, Config.new, Std.bind_ok]
  rw [← suits]
  by_cases low : 68 ≤ mtu.val
  swap
  · exact ⟨none, IpLayerTop.new_none_below im.mem (Nat.lt_of_not_le low) _ _, by simp [low], fun _ no => nomatch no⟩
  have settings := (configValid_eq mtu ipv4Key).trans
    (congrArg ok (decide_eq_true (by unfold LINK_MTU_MIN; exact low)))
  cases valid with
  | false => exact ⟨none, IpLayerTop.new_none_invalid settings validRun, by simp, fun _ no => nomatch no⟩
  | true =>
  cases fits with
  | false => exact ⟨none, IpLayerTop.new_none_unfit settings validRun laid fitRun, by simp, fun _ no => nomatch no⟩
  | true =>
    obtain ⟨_, _, payloads, _⟩ := payload_limits_bounds mtu (suits.mp ⟨rfl, rfl⟩).room.longest
    obtain ⟨ip, new, payload⟩ := IpLayerTop.new_makes StackDriven.ipMem_laws settings validRun laid fitRun payloads
    refine ⟨some ip, new, by simp [low], ?_⟩
    rintro _ ⟨⟩
    rw [payload]
    exact payloads

end StackDifftest
