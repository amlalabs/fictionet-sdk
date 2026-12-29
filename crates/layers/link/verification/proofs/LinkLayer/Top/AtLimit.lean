import LayerRfc.Restrict
import LinkLayer.Effect.ReceiveLimit.EveryCall
import LinkLayer.Inv.State.Ring

/-! # The rules, met with a receive limit

A frame longer than the receive limit is dropped, so what `MeetsRfc` says of an arrival holds of a frame that
fits. The relations of the link say nothing of the limit; `AtLimit limit Rel` is `Rel` of a link whose limit is
`limit`, and every call but `set_receive_limit` keeps it. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_link LinkLayerState
open Machines Machines.Calls

set_option autoImplicit false

namespace LinkReceiveLimit

variable {lm : _root_.Link.Calls.LinkMemory}

/-- What crossed the link. -/
local notation "Crossing" => List (Ev (fictionet_interface_frames.Wire (Slice U8))
  (fictionet_interface_packets.ToIp (Slice U8)) (fictionet_interface_packets.Frame U32)
  fictionet_interface_packets.Taken fictionet_interface_frames.Device fictionet_interface_frames.Device
  fictionet_interface_packets.LinkCall fictionet_interface_packets.LinkAnswer
  fictionet_interface_datagrams.SendRefusal)

variable {E B U W D : Type} {r : Rfc E B U W D}

/-- `Rel`, of a link whose receive limit is `limit`. -/
abbrev AtLimit (limit : Usize) (Rel : lm.State → List E → Crossing → Prop) : lm.State → List E → Crossing → Prop :=
  fun s l h => Rel s l h ∧ s.receive_limit = limit

/-- `Rel`, of a link that takes a frame of any length, as a new one does. -/
abbrev Unlimited (Rel : lm.State → List E → Crossing → Prop) : lm.State → List E → Crossing → Prop :=
  AtLimit core.num.Usize.MAX Rel

/-- Every call keeps the limit. -/
theorem limit_keeps (R : lm.State → Prop) (limit : Usize) :
    Keeps lm.takes linkApi R (fun s => s.receive_limit = limit) where
  arrive _ at_ ran := (arrive_keeps ran).trans at_
  refused _ at_ ran := (refused_keeps ran).trans at_
  call _ at_ ran := (call_keeps ran).trans at_
  pull _ at_ ran := (pull_keeps ran).trans at_
  header _ at_ ran := (header_keeps ran).trans at_
  wrap _ at_ ran := (wrap_keeps ran).trans at_
  want _ at_ ran := (want_keeps ran).trans at_
  prepare _ at_ ran := (prepare_keeps ran).trans at_
  emit _ at_ ran := (emit_keeps ran).trans at_
  unsent {_ _ _ why} _ at_ ran := (unsent_keeps (why := why) ran).trans at_
  deferred _ at_ ran := (deferred_keeps ran).trans at_
  unblocked _ at_ ran := (unblocked_keeps ran).trans at_
  release at_ ran := Library.ok_inj ran ▸ at_

variable {Rel : lm.State → List E → Crossing → Prop} {bound : Nat}
  {rd : Reading B U W D (Took (fictionet_interface_frames.Wire (Slice U8)) fictionet_interface_datagrams.SendRefusal)
    (Told (fictionet_interface_packets.ToIp (Slice U8)) fictionet_interface_packets.LinkAnswer
      fictionet_interface_datagrams.SendRefusal)
    (Asked (fictionet_interface_packets.Frame U32) fictionet_interface_packets.Taken
      fictionet_interface_packets.LinkCall)
    (Item fictionet_interface_frames.Device fictionet_interface_frames.Device)}
  {sized : fictionet_interface_packets.Frame U32 → Nat → Prop}
  {sizedDown : fictionet_interface_frames.Device → Nat → Prop}

/-- The rules met at `limit`: from the arrival of a frame that fits the link's own limit, and from every other
clause. `others` is asked for no arrival at all, so it is `MeetsRfc` without its clause `arrive`. -/
theorem meets_at_limit
    (others : MeetsRfc lm.takes linkApi r rd bound (fun _ _ => True) (fun _ _ => True) Rel sized sizedDown
      (arrivalEvidence := some fun _ => False))
    (arrive : ∀ {s l h} (now : U64) (b : fictionet_interface_frames.Wire (Slice U8)), Rel s l h →
      b.bytes.length ≤ s.receive_limit.val →
      ∃ a s', lm.takes.arrive s now b = ok (a, s') ∧ Hands (fun _ _ => True) b a ∧
        ((∃ es, (a ≠ .Held → Rel s' (l ++ es) (h ++ .below b :: answer a)) ∧
          r.At (r.clock l now) es ∧ OnTime r l es (r.clock l now) (r.clock l now) ∧
          (a = .Held → HeldThen lm.takes r (fun _ _ => True) Rel s' (l ++ es) (h ++ [.below b]) now) ∧
          ∀ x, a = .Up x → ∀ why, True → ∃ s'' es', lm.takes.refused s' now why = ok s'' ∧
            Rel s'' (l ++ es ++ es') (h ++ .below b :: answer a ++ [.above (.refusal why)]) ∧
            r.At (r.clock (l ++ es) now) es' ∧
            OnTime r (l ++ es) es' (r.clock (l ++ es) now) (r.clock (l ++ es) now)) ∨
         (a = .Done ∧ (OwesPrepare lm.takes s now ∨ HeldBack lm.takes s now) ∧
          r.controlOnly l (rd.below (downs h) (.record b)) ∧
          ∃ es, Rel s' (l ++ es) (h ++ [.offered b]) ∧
          r.At (r.clock l now) es ∧ OnTime r l es (r.clock l now) (r.clock l now))))
    (limit : Usize) :
    MeetsRfc lm.takes linkApi r rd bound (fun _ _ => True) (fun _ _ => True) (AtLimit limit Rel) sized sizedDown
      (arrivalEvidence := some fun b => b.bytes.length ≤ limit.val) :=
  have keep := limit_keeps (fun s => ∃ l h, Rel s l h) limit
  have rest := others.restrict keep
  { kept := rest.kept
    call := rest.call
    pull := rest.pull
    header := rest.header
    want := rest.want
    prepare := rest.prepare
    unblocked := rest.unblocked
    wake := rest.wake
    progress := rest.progress
    arrive := by
      rintro s l h now b ⟨rel, at_⟩ fits
      obtain ⟨a, s', ran, hands, taken⟩ := arrive now b rel (at_.symm ▸ fits)
      have at' : s'.receive_limit = limit := (arrive_keeps ran).trans at_
      refine ⟨a, s', ran, hands, ?_⟩
      rcases taken with ⟨es, after, time, on, held, up⟩ | ⟨done, owes, control, es, after, time, on⟩
      · refine .inl ⟨es, fun open_ => ⟨after open_, at'⟩, time, on, fun is => (held is).restrict (keep.log (rd := rd)) at', ?_⟩
        intro x is why back
        obtain ⟨s'', es', refused, after', time', on'⟩ := up x is why back
        exact ⟨s'', es', refused, ⟨after', (refused_keeps refused).trans at'⟩, time', on'⟩
      · exact .inr ⟨done, owes, control, es, ⟨after, at'⟩, time, on⟩ }

/-- With no limit every frame fits. -/
theorem meets_unlimited
    (meets : ∀ limit, MeetsRfc lm.takes linkApi r rd bound (fun _ _ => True) (fun _ _ => True)
      (AtLimit limit Rel) sized sizedDown (arrivalEvidence := some fun b => b.bytes.length ≤ limit.val)) :
    MeetsRfc lm.takes linkApi r rd bound (fun _ _ => True) (fun _ _ => True) (Unlimited Rel) sized sizedDown :=
  { meets core.num.Usize.MAX with
    arrive := fun now b rel => (meets core.num.Usize.MAX).arrive now b rel
      (Nat.not_lt.mp (LinkEffect.slice_len_not_gt_max b.bytes)) }

end LinkReceiveLimit
