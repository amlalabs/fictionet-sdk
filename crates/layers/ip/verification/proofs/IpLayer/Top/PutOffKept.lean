import IpLayer.Top.PutOff

/-! # The calls that start no wait

`PutOffKept a b`: whatever IP waits for at `b` it waited for at `a`, and as long. Every call keeps this but
`deferred_for`, which starts a wait. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerMoves
set_option autoImplicit false

namespace IpLayerTop

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type} {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
  {a b c : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {now : U64}

structure PutOffKept (a b : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) : Prop where
  named : ¬ PutOffUnnamed a → ¬ PutOffUnnamed b
  same : ∀ {t hop}, PutOff b t hop → ∀ later, PutOff b later hop ↔ PutOff a later hop

namespace PutOffKept

theorem refl (a : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) : PutOffKept a a := ⟨id, fun _ _ => .rfl⟩

theorem trans (first : PutOffKept a b) (second : PutOffKept b c) : PutOffKept a c :=
  ⟨second.named ∘ first.named, fun {t _} put later =>
    (second.same put later).trans (first.same ((second.same put t).mp put) later)⟩

private theorem of (kept : DeferralKept a b) : PutOffKept a b := ⟨kept.named, kept.put_off⟩

/-- A call on the host alone, as joining or leaving a group. -/
theorem host (host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) : PutOffKept a { a with host } := .of (host_deferral host)

theorem arrive (laws : MemLaws mem) {below : fictionet_interface_packets.ToIp (Slice U8)} {answer}
    (ran : (Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32LeadingFrameU32SendRefusalOptionRefused
      mem).arrive a now below = ok (answer, b)) : PutOffKept a b := .of (arrive_deferral laws ran)

theorem prepare (laws : MemLaws mem) {offered}
    (ran : Ip.Insts.Fictionet_coreLayerLayerIpSendU32LeadingFrameU32SendRefusal.prepare mem a now = ok (offered, b)) :
    PutOffKept a b := .of (prepare_deferral laws ran).1

theorem expire (laws : MemLaws mem) (ran : Ip.expire mem a now = ok b) : PutOffKept a b :=
  .of (ip_expire_moves laws ran).deferral

theorem emit {out out' : Slice U8}
    (ran : Ip.Insts.Fictionet_coreLayerLayerIpSendU32LeadingFrameU32SendRefusal.emit mem a now out = ok (b, out')) :
    PutOffKept a b := .of (emit_deferral ran)

theorem unsent {why : fictionet_interface_datagrams.SendRefusal}
    (ran : Ip.Insts.Fictionet_coreLayerLayerIpSendU32LeadingFrameU32SendRefusal.unsent mem a now why = ok b) :
    PutOffKept a b := .of (unsent_deferral (now := now) (why := why) ran)

theorem lower_progress
    (ran : Ip.Insts.Fictionet_coreLayerLayerIpSendU32LeadingFrameU32SendRefusal.lower_progress mem a = ok b) :
    PutOffKept a b := .of (ip_lower_progress_moves (now := 0#u64) (learns := False) ran).deferral

theorem want {request : fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading}
    (ran : Ip.Insts.Fictionet_coreLayerLayerIpSendU32LeadingFrameU32SendRefusal.want mem a now request = ok b) :
    PutOffKept a b := .of (want_deferral ran)

theorem wrap {request : fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading} {out out' : Slice U8}
    (ran : Ip.Insts.Fictionet_coreLayerLayerIpSendU32LeadingFrameU32SendRefusal.wrap mem a now request out = ok (b, out')) :
    PutOffKept a b := .of (wrap_deferral ran)

theorem take_failed_v6 {failure}
    (ran : Ip.Insts.Fictionet_coreLayerLayerIpSendU32LeadingFrameU32SendRefusal.take_failed_v6 mem a = ok (failure, b)) :
    PutOffKept a b := .of (take_failed_v6_deferral (mem := mem) ran)

theorem refused {why}
    (ran : Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32LeadingFrameU32SendRefusalOptionRefused.refused
      mem a now why = ok b) : PutOffKept a b := .of (refused_deferral ran)

theorem release {refused : Option (Option Refused)}
    (ran : Ip.Insts.Fictionet_coreLayerHoldsOptionRefused.release mem a now refused = ok b) : PutOffKept a b :=
  .of (release_deferral ran)

theorem path_too_big {told : fictionet_interface_datagrams.TooBig} (ran : Ip.path_too_big mem a now told = ok b) :
    PutOffKept a b := .of (path_too_big_deferral ran)

theorem set_any_ip {any_ip : Bool} (ran : Ip.set_any_ip mem a now any_ip = ok b) : PutOffKept a b :=
  .of (set_any_ip_deferral ran)

theorem set_acquiring4 {acquiring : Bool} (ran : Ip.set_acquiring4 mem a acquiring = ok b) : PutOffKept a b :=
  .of (set_acquiring4_deferral ran)

theorem set_gateway4 {gateway4 : U32} {learned : Option Redirect4}
    (ran : Ip.set_gateway4 mem a now gateway4 learned = ok b) : PutOffKept a b := .of (set_gateway4_deferral ran)

theorem configure6 {addresses : Slice Cidr6} {gateway6 : U128}
    (ran : Ip.configure6 mem a now addresses gateway6 = ok b) : PutOffKept a b := .of (configure6_deferral ran)

end PutOffKept

end IpLayerTop
