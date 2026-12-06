import UdpLayer.Inv.Sim
import UdpLayer.Lemmas.Rfc.IpRecord
import UdpLayer.Record.Build.IcmpMessage
import DatagramsInterface.Effect.ErroredBytes
import DatagramsInterface.Effect.ErroredDestination
import DatagramsInterface.Effect.ErroredHeader
import DatagramsInterface.Effect.ErroredHeaderAt
import DatagramsInterface.Effect.ErroredIpv6
import DatagramsInterface.Effect.ErroredMessage
import DatagramsInterface.Effect.ErroredOriginalHeader
import DatagramsInterface.Effect.ErroredQuoted
import DatagramsInterface.Effect.ErroredSource
import DatagramsInterface.Effect.ErroredSpecificDestination
import DatagramsInterface.Lemmas.Read

/-! # ICMP error reports: reading the quoted datagram

The calls of `Errored<&[u8]>` (`interfaces/datagrams`) that `report` reads
never fail (`errored_*_total`); `erroredOf` and `icmpOf` read the report as
`rfc/udp`'s ICMP error. -/

open Aeneas Aeneas.Std Result fictionet_layer_udp UdpLayerRfc UdpQueue
open Machines Machines.Calls

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace UdpLayerSim

theorem errored_header_total (e : fictionet_interface_datagrams.Errored (Slice U8)) :
    ∃ r, fictionet_interface_datagrams.ErroredSharedASliceU8.header e = ok r ∧
      r.val = if e.start.val ≤ e.packet.length then e.packet.val.slice 0 e.start.val else [] := by
  refine ⟨DatagramsEffect.withinSlice e.packet 0#usize (UScalar.cast .Usize e.start),
    DatagramsEffect.errored_header_eq e, ?_⟩
  rw [DatagramsInterface.withinSlice_val, U32.cast_Usize_val_eq]
  simp

theorem errored_bytes_total (e : fictionet_interface_datagrams.Errored (Slice U8)) :
    ∃ r, fictionet_interface_datagrams.ErroredSharedASliceU8.bytes e = ok r ∧
      r.val = if e.start.val ≤ e.end.val ∧ e.end.val ≤ e.packet.length then
        e.packet.val.slice e.start.val e.end.val else [] := by
  refine ⟨DatagramsEffect.withinSlice e.packet (UScalar.cast .Usize e.start)
      (UScalar.cast .Usize e.end), DatagramsEffect.errored_bytes_eq e, ?_⟩
  rw [DatagramsInterface.withinSlice_val, U32.cast_Usize_val_eq, U32.cast_Usize_val_eq]

theorem errored_original_header_total (e : fictionet_interface_datagrams.Errored (Slice U8)) :
    ∃ r, fictionet_interface_datagrams.ErroredSharedASliceU8.original_header e = ok r ∧
      r.val = if e.start.val + 8 ≤ e.upper.val ∧ e.upper.val ≤ e.packet.length then
        e.packet.val.slice (e.start.val + 8) e.upper.val else [] := by
  refine ⟨DatagramsEffect.withinSlice e.packet
      (core.num.Usize.saturating_add (UScalar.cast .Usize e.start) 8#usize)
      (UScalar.cast .Usize e.upper), DatagramsEffect.errored_original_header_eq e, ?_⟩
  rw [DatagramsInterface.withinSlice_val]
  have hs : (UScalar.cast .Usize e.start).val = e.start.val := U32.cast_Usize_val_eq _
  have hu : (UScalar.cast .Usize e.upper).val = e.upper.val := U32.cast_Usize_val_eq _
  have h8 : (8#usize).val = 8 := rfl
  have hsat : (core.num.Usize.saturating_add (UScalar.cast .Usize e.start) 8#usize).val =
      min (UScalar.max .Usize) (e.start.val + 8) := by
    rw [core.num.Usize.saturating_add_val_eq, hs, h8]
  rw [hsat, hu]
  have hu_le : e.upper.val ≤ UScalar.max .Usize := by
    have := e.upper.hBounds
    have hmx : 4294967295 ≤ UScalar.max .Usize := by scalar_tac
    simp only [UScalarTy.numBits] at this
    omega
  by_cases hle : e.start.val + 8 ≤ UScalar.max .Usize
  · rw [Nat.min_eq_right hle]
  · rw [Nat.min_eq_left (by omega)]
    have hnot : ¬ (e.start.val + 8 ≤ e.upper.val ∧ e.upper.val ≤ e.packet.length) := by omega
    rw [ite_eq_right hnot]
    split
    · rename_i hcond
      have heq : UScalar.max .Usize = e.upper.val := by omega
      rw [heq]
      simp [List.slice]
    · rfl

theorem errored_quoted_total (e : fictionet_interface_datagrams.Errored (Slice U8)) :
    ∃ r, fictionet_interface_datagrams.ErroredSharedASliceU8.quoted e = ok r ∧
      r.val = if e.upper.val ≤ e.end.val ∧ e.end.val ≤ e.packet.length then
        e.packet.val.slice e.upper.val e.end.val else [] := by
  refine ⟨DatagramsEffect.withinSlice e.packet (UScalar.cast .Usize e.upper)
      (UScalar.cast .Usize e.end), DatagramsEffect.errored_quoted_eq e, ?_⟩
  rw [DatagramsInterface.withinSlice_val, U32.cast_Usize_val_eq, U32.cast_Usize_val_eq]

theorem errored_ipv6_total (e : fictionet_interface_datagrams.Errored (Slice U8)) :
    fictionet_interface_datagrams.ErroredSharedASliceU8.ipv6 e =
      ok (decide ((e.packet.val.getD (if e.start = 0#u32 then 8 else 0) 0#u8).val / 16 = 6)) := by
  rw [DatagramsEffect.errored_ipv6_eq]
  unfold DatagramsEffect.erroredIsIpv6 DatagramsEffect.erroredHeaderAt
  by_cases h0 : e.start = 0#u32 <;> simp only [h0, ↓reduceIte] <;> rfl

theorem errored_source_total (e : fictionet_interface_datagrams.Errored (Slice U8)) :
    let hdrAt : Nat := if e.start = 0#u32 then 8 else 0
    let v6 : Bool := decide ((e.packet.val.getD hdrAt 0#u8).val / 16 = 6)
    ∃ a, fictionet_interface_datagrams.ErroredSharedASliceU8.source e = ok a ∧
      (match a with | .V4 _ => false | .V6 _ => true) = v6 ∧
      addrOcts a = if v6 then
        if hdrAt + 24 ≤ e.packet.length then octs ((e.packet.val.drop (hdrAt + 8)).take 16)
        else List.replicate 16 0
      else
        if hdrAt + 16 ≤ e.packet.length then octs ((e.packet.val.drop (hdrAt + 12)).take 4)
        else List.replicate 4 0 := by
  dsimp only
  set hdrAt : Nat := if e.start = 0#u32 then 8 else 0 with hhdrAt
  set v6 : Bool := decide ((e.packet.val.getD hdrAt 0#u8).val / 16 = 6) with hv6def
  have hipv6 : fictionet_interface_datagrams.ErroredSharedASliceU8.ipv6 e = ok v6 :=
    errored_ipv6_total e
  by_cases h0 : e.start = 0#u32
  · have hha : hdrAt = 8 := by simp [hhdrAt, h0]
    have hhat : fictionet_interface_datagrams.ErroredSharedASliceU8.header_at e = ok 8#usize := by
      rw [DatagramsEffect.errored_header_at_eq]
      simp only [DatagramsEffect.erroredHeaderAt, h0, ↓reduceIte]
    cases hv6 : v6
    · obtain ⟨i12, hi12, hi12v⟩ := add_ok 8#usize 12#usize (by scalar_tac)
      have hi12eq : i12 = 20#usize := UScalar.eq_of_val_eq (by simpa using hi12v)
      subst hi12eq
      obtain ⟨a, ha_run, hav⟩ := DatagramsInterface.four_run_val e.packet 20#usize (by scalar_tac)
      refine ⟨.V4 a, DatagramsEffect.errored_source_of_run (.v4 hhat (by rw [hipv6, hv6]) hi12 ha_run),
        rfl, ?_⟩
      simp only [addrOcts, hav, hha, Bool.false_eq_true, ↓reduceIte]
      by_cases h : 24 ≤ e.packet.length <;> simp [h]
    · obtain ⟨i8, hi8, hi8v⟩ := add_ok 8#usize 8#usize (by scalar_tac)
      have hi8eq : i8 = 16#usize := UScalar.eq_of_val_eq (by simpa using hi8v)
      subst hi8eq
      obtain ⟨a, ha_run, hav⟩ := DatagramsInterface.sixteen_run_val e.packet 16#usize (by scalar_tac)
      refine ⟨.V6 a, DatagramsEffect.errored_source_of_run (.v6 hhat (by rw [hipv6, hv6]) hi8 ha_run),
        rfl, ?_⟩
      simp only [addrOcts, hav, hha, ↓reduceIte]
      by_cases h : 32 ≤ e.packet.length <;> simp [h]
  · have hha : hdrAt = 0 := by simp [hhdrAt, h0]
    have hhat : fictionet_interface_datagrams.ErroredSharedASliceU8.header_at e = ok 0#usize := by
      rw [DatagramsEffect.errored_header_at_eq]
      simp only [DatagramsEffect.erroredHeaderAt, h0, ↓reduceIte]
    cases hv6 : v6
    · obtain ⟨i12, hi12, hi12v⟩ := add_ok 0#usize 12#usize (by scalar_tac)
      have hi12eq : i12 = 12#usize := UScalar.eq_of_val_eq (by simpa using hi12v)
      subst hi12eq
      obtain ⟨a, ha_run, hav⟩ := DatagramsInterface.four_run_val e.packet 12#usize (by scalar_tac)
      refine ⟨.V4 a, DatagramsEffect.errored_source_of_run (.v4 hhat (by rw [hipv6, hv6]) hi12 ha_run),
        rfl, ?_⟩
      simp only [addrOcts, hav, hha, Bool.false_eq_true, ↓reduceIte]
      by_cases h : 16 ≤ e.packet.length <;> simp [h]
    · obtain ⟨i8, hi8, hi8v⟩ := add_ok 0#usize 8#usize (by scalar_tac)
      have hi8eq : i8 = 8#usize := UScalar.eq_of_val_eq (by simpa using hi8v)
      subst hi8eq
      obtain ⟨a, ha_run, hav⟩ := DatagramsInterface.sixteen_run_val e.packet 8#usize (by scalar_tac)
      refine ⟨.V6 a, DatagramsEffect.errored_source_of_run (.v6 hhat (by rw [hipv6, hv6]) hi8 ha_run),
        rfl, ?_⟩
      simp only [addrOcts, hav, hha, ↓reduceIte]
      by_cases h : 24 ≤ e.packet.length <;> simp [h]

theorem errored_destination_total (e : fictionet_interface_datagrams.Errored (Slice U8)) :
    let hdrAt : Nat := if e.start = 0#u32 then 8 else 0
    let v6 : Bool := decide ((e.packet.val.getD hdrAt 0#u8).val / 16 = 6)
    let src : Udp.Bytes :=
      if v6 then
        if hdrAt + 24 ≤ e.packet.length then octs ((e.packet.val.drop (hdrAt + 8)).take 16)
        else List.replicate 16 0
      else
        if hdrAt + 16 ≤ e.packet.length then octs ((e.packet.val.drop (hdrAt + 12)).take 4)
        else List.replicate 4 0
    ∃ a, fictionet_interface_datagrams.ErroredSharedASliceU8.destination e = ok a ∧
      addrOcts a = if e.start = 0#u32 then src
        else if v6 then
          if 40 ≤ e.packet.length then octs ((e.packet.val.drop 24).take 16) else List.replicate 16 0
        else
          if 20 ≤ e.packet.length then octs ((e.packet.val.drop 16).take 4) else List.replicate 4 0 := by
  dsimp only
  set hdrAt : Nat := if e.start = 0#u32 then 8 else 0 with hhdrAt
  set v6 : Bool := decide ((e.packet.val.getD hdrAt 0#u8).val / 16 = 6) with hv6def
  have hipv6 : fictionet_interface_datagrams.ErroredSharedASliceU8.ipv6 e = ok v6 :=
    errored_ipv6_total e
  by_cases h0 : e.start = 0#u32
  · obtain ⟨a, ha, -, haoct⟩ := errored_source_total e
    exact ⟨a, DatagramsEffect.errored_destination_of_run
        (.same_as_source h0 (DatagramsEffect.errored_source_to_run ha)),
      by simp only [h0, ↓reduceIte]; exact haoct⟩
  · cases hv6 : v6
    · obtain ⟨a, ha_run, hav⟩ := DatagramsInterface.four_run_val e.packet 16#usize (by scalar_tac)
      refine ⟨.V4 a, DatagramsEffect.errored_destination_of_run
          (.v4 h0 (by rw [hipv6, hv6]) ha_run), ?_⟩
      simp only [addrOcts, hav, h0, ↓reduceIte, Bool.false_eq_true]
      by_cases h : 20 ≤ e.packet.length <;> simp [h]
    · obtain ⟨a, ha_run, hav⟩ := DatagramsInterface.sixteen_run_val e.packet 24#usize (by scalar_tac)
      refine ⟨.V6 a, DatagramsEffect.errored_destination_of_run
          (.v6 h0 (by rw [hipv6, hv6]) ha_run), ?_⟩
      simp only [addrOcts, hav, h0, ↓reduceIte]
      by_cases h : 40 ≤ e.packet.length <;> simp [h]

theorem errored_specific_destination_total (e : fictionet_interface_datagrams.Errored (Slice U8)) :
    let hdrAt : Nat := if e.start = 0#u32 then 8 else 0
    let v6 : Bool := decide ((e.packet.val.getD hdrAt 0#u8).val / 16 = 6)
    let src : Udp.Bytes :=
      if v6 then
        if hdrAt + 24 ≤ e.packet.length then octs ((e.packet.val.drop (hdrAt + 8)).take 16)
        else List.replicate 16 0
      else
        if hdrAt + 16 ≤ e.packet.length then octs ((e.packet.val.drop (hdrAt + 12)).take 4)
        else List.replicate 4 0
    let dst : Udp.Bytes :=
      if e.start = 0#u32 then src
      else if v6 then
        if 40 ≤ e.packet.length then octs ((e.packet.val.drop 24).take 16) else List.replicate 16 0
      else
        if 20 ≤ e.packet.length then octs ((e.packet.val.drop 16).take 4) else List.replicate 4 0
    ∃ o, fictionet_interface_datagrams.ErroredSharedASliceU8.specific_destination e = ok o ∧
      o.map addrOcts = match e.specific with
        | .Destination => some dst
        | .Own4 a => some (octs a.val)
        | .Unknown => none
        | .Acquiring => none := by
  dsimp only
  cases hsp : e.specific with
  | Destination =>
    obtain ⟨a, ha, haoct⟩ := errored_destination_total e
    exact ⟨some a, DatagramsEffect.errored_specific_destination_of_run
        (.destination hsp (DatagramsEffect.errored_destination_to_run ha)),
      by simp [haoct]⟩
  | Own4 a =>
    exact ⟨some (.V4 a), DatagramsEffect.errored_specific_destination_of_run (.own4 hsp), rfl⟩
  | Unknown =>
    exact ⟨none, DatagramsEffect.errored_specific_destination_of_run (.unknown hsp), rfl⟩
  | Acquiring =>
    exact ⟨none, DatagramsEffect.errored_specific_destination_of_run (.acquiring hsp), rfl⟩

theorem errored_message_total (e : fictionet_interface_datagrams.Errored (Slice U8)) :
    fictionet_interface_datagrams.ErroredSharedASliceU8.message e =
      ok (UdpBuild.icmpMessage (e.packet.val.getD e.start.val 0#u8) (e.packet.val.getD (e.start.val + 1) 0#u8) (Std.Array.make 4#usize [
             e.packet.val.getD (e.start.val + 4) 0#u8,
             e.packet.val.getD (e.start.val + 5) 0#u8,
             e.packet.val.getD (e.start.val + 6) 0#u8,
             e.packet.val.getD (e.start.val + 7) 0#u8 ])) := by
  have hsat : ∀ k : Usize,
      e.packet.val.getD (core.num.Usize.saturating_add (UScalar.cast .Usize e.start) k).val 0#u8 =
      e.packet.val.getD (e.start.val + k.val) 0#u8 := by
    intro k
    have hcast : (UScalar.cast .Usize e.start).val = e.start.val := U32.cast_Usize_val_eq e.start
    have hval : (core.num.Usize.saturating_add (UScalar.cast .Usize e.start) k).val =
        min (UScalar.max .Usize) (e.start.val + k.val) := by
      rw [core.num.Usize.saturating_add_val_eq, hcast]
    rw [hval]
    have hp : e.packet.val.length ≤ UScalar.max .Usize := by have := e.packet.property; scalar_tac
    by_cases hlt : e.start.val + k.val < e.packet.val.length
    · rw [Nat.min_eq_right (by omega)]
    · have hge1 : e.packet.val.length ≤ e.start.val + k.val := by omega
      have hge2 : e.packet.val.length ≤ min (UScalar.max .Usize) (e.start.val + k.val) := by omega
      simp [List.getD, List.getElem?_eq_none hge1, List.getElem?_eq_none hge2]
  rw [DatagramsEffect.errored_message_eq]
  unfold DatagramsEffect.erroredMessageOf
  simp only [hsat, U32.cast_Usize_val_eq]
  rfl

/-- An ICMP error IP hands up (`Errored`), read as `rfc/udp`'s `IcmpError`. -/
def erroredOf (e : fictionet_interface_datagrams.Errored (Slice U8)) :
    Udp.Host.IcmpError Msg :=
  let hdrAt : Nat := if e.start = 0#u32 then 8 else 0
  let v6 : Bool := decide ((e.packet.val.getD hdrAt 0#u8).val / 16 = 6)
  let src : Udp.Bytes :=
    if v6 then
      if hdrAt + 24 ≤ e.packet.length then octs ((e.packet.val.drop (hdrAt + 8)).take 16)
      else List.replicate 16 0
    else
      if hdrAt + 16 ≤ e.packet.length then octs ((e.packet.val.drop (hdrAt + 12)).take 4)
      else List.replicate 4 0
  let dst : Udp.Bytes :=
    if e.start = 0#u32 then src
    else if v6 then
      if 40 ≤ e.packet.length then octs ((e.packet.val.drop 24).take 16) else List.replicate 16 0
    else
      if 20 ≤ e.packet.length then octs ((e.packet.val.drop 16).take 4) else List.replicate 4 0
  let sd : Option Udp.Bytes :=
    match e.specific with
    | .Destination => some dst
    | .Own4 a => some (octs a.val)
    | .Unknown | .Acquiring => none
  let hdr : Udp.Bytes :=
    if e.start.val ≤ e.packet.length then octs (e.packet.val.slice 0 e.start.val) else []
  let bytes : Udp.Bytes :=
    if e.start.val ≤ e.end.val ∧ e.end.val ≤ e.packet.length then
      octs (e.packet.val.slice e.start.val e.end.val)
    else []
  let orig : Udp.Bytes :=
    if e.start.val + 8 ≤ e.upper.val ∧ e.upper.val ≤ e.packet.length then
      octs (e.packet.val.slice (e.start.val + 8) e.upper.val)
    else []
  let quoted : Udp.Bytes :=
    if e.upper.val ≤ e.end.val ∧ e.end.val ≤ e.packet.length then
      octs (e.packet.val.slice e.upper.val e.end.val)
    else []
  let msg : Msg :=
    (UdpBuild.icmpMessage (e.packet.val.getD e.start.val 0#u8) (e.packet.val.getD (e.start.val + 1) 0#u8) (Std.Array.make 4#usize [
        e.packet.val.getD (e.start.val + 4) 0#u8,
        e.packet.val.getD (e.start.val + 5) 0#u8,
        e.packet.val.getD (e.start.val + 6) 0#u8,
        e.packet.val.getD (e.start.val + 7) 0#u8 ]))
  { control :=
      { ipv6 := v6
        source := src
        destination := dst
        hopLimit := e.hop_limit.val
        fragmentHeader := e.fragment_header
        header := hdr
        specDest := sd
        bytes := bytes }
    protocol := e.protocol.val
    originalHeader := orig
    quoted := quoted
    message := msg }

/-- An ICMP error UDP hands up (`TransportError`), read as `rfc/udp`'s `IcmpError`. -/
def icmpOf (e : fictionet_interface_datagrams.TransportError (Slice U8) Msg) :
    Udp.Host.IcmpError Msg where
  control :=
    { ipv6 := match e.control.source with | .V4 _ => false | .V6 _ => true
      source := addrOcts e.control.source
      destination := addrOcts e.control.destination
      hopLimit := e.control.hop_limit.val
      fragmentHeader := e.control.fragment_header
      header := octs e.control.header.val
      specDest := e.control.spec_dest.map addrOcts
      bytes := octs e.control.bytes.val }
  protocol := e.protocol.val
  originalHeader := octs e.original_header.val
  quoted := octs e.quoted.val
  message := e.message

end UdpLayerSim
