import FictionetEngineDhcp
import DhcpBehavior
import DhcpEngine.Effect.Send.Defs

/-! # The client's refinement map

`ClientRefines` ties an engine `Client` to the RFC spec's
`Dhcp.ClientState`, through the conversions from the translated values to
the spec's (`ofU8`, `ofU32`, `ofBytes`, `phaseOf`, `leaseOf`). -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp fictionet_proto_dhcp
open DhcpAddress (num)

namespace DhcpEngineClient

variable {B E M O Q V W S : Type}

/-! ## Spec conversions -/

/-- Convert a translated `U8` to `UInt8`. -/
abbrev ofU8 (x : U8) : UInt8 := ⟨x.bv⟩

/-- Convert a list of translated `U8` to `Dhcp.Bytes`. -/
abbrev ofBytes (l : List U8) : Dhcp.Bytes := l.map ofU8

/-- Convert a translated `U32` to `Dhcp.IPv4`. -/
abbrev ofU32 (x : U32) : Dhcp.IPv4 := UInt32.ofNat x.val

/-- Convert a translated `U16` to `UInt16`. -/
abbrev ofU16 (x : U16) : UInt16 := UInt16.ofNat x.val

/-- Map engine `Phase` to RFC `Dhcp.ClientPhase`. -/
def phaseOf : Phase → Dhcp.ClientPhase
  | .Init => .init
  | .InitReboot => .initReboot
  | .Selecting => .selecting
  | .Requesting => .requesting
  | .Bound => .bound
  | .Renewing => .renewing
  | .Rebinding => .rebinding
  | .Rebooting => .rebooting
  | .Informing => .informing
  | .Informed => .informed
  | .Stopped => .init

/-- Map engine `Lease` to RFC `Dhcp.Lease`. -/
def leaseOf {B : Type} (l : Lease B) : Dhcp.Lease where
  addr := ofU32 (num l.configuration.address)
  server := ofU32 (num l.server)
  t1 := l.t1.map (·.val)
  t2 := l.t2.map (·.val)
  expiry := l.expires.map (·.val)

/-- State refinement relation tying an engine `Client` to a spec `Dhcp.ClientState`.
The client identifier is read from the configuration's values arena. -/
structure ClientRefines (inst : Memory M B O Q V W S)
    (c : Client B M O Q V W S) (s : Dhcp.ClientState) : Prop where
  phase : s.phase = phaseOf c.phase
  htype : s.htype = ofU8 c.config.htype
  hw : s.hw = ofBytes (DhcpEngineSend.hwOf c.config)
  client_id : ∀ vals, inst.coreconvertAsRefSelf_ValuesSliceU8Inst.as_ref c.values = ok vals →
    s.clientId = (DhcpEngineSend.clientIdOf c.config vals.val).map ofBytes
  xid : s.xid = ofU32 c.xid
  lease : s.lease = c.lease.map leaseOf
  inform_addr : c.phase = Phase.Informing → s.informAddr = c.inform_address.map DhcpEngineSend.ipOf

theorem ofU32_inj {a b : U32} (h : ofU32 a = ofU32 b) : a = b := by
  apply UScalar.eq_of_val_eq
  have ha : a.val < 2 ^ 32 := by scalar_tac
  have hb : b.val < 2 ^ 32 := by scalar_tac
  have hv := congrArg UInt32.toNat h
  simp only [ofU32, UInt32.toNat_ofNat'] at hv
  omega

theorem ofU32_eq_iff (a b : U32) : ofU32 a = ofU32 b ↔ a = b :=
  ⟨ofU32_inj, fun h => by rw [h]⟩

theorem ofU8_inj {a b : U8} (h : ofU8 a = ofU8 b) : a = b := by
  apply UScalar.eq_of_val_eq
  have := congrArg UInt8.toNat h
  simpa [ofU8] using this

theorem ofBytes_eq_iff (a b : List U8) : ofBytes a = ofBytes b ↔ a = b := by
  constructor
  · intro h
    induction a generalizing b with
    | nil => cases b <;> simp_all [ofBytes]
    | cons x xs ih =>
      cases b with
      | nil => simp [ofBytes] at h
      | cons y ys =>
        simp only [ofBytes, List.map_cons, List.cons.injEq] at h
        exact congrArg₂ List.cons (ofU8_inj h.1) (ih ys h.2)
  · intro h; rw [h]

end DhcpEngineClient
