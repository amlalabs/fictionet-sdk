import DnsEngine.Lemmas.Responder.Lookup.Frame.Stage

/-! # `push` and `add` fail only at the limit

The sections have a row for each of the `most` records that a reply may hold, and one for OPT (`Seats`). `push` answers `Full` only when the
reply holds `most` records already, and leaves the reply as it was. `add` can also run out of stage, so it is `Full` for the same reason alone
when the stage has room for the row's name and data. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsResponderLookupFrame DnsEffect.Responder.Resolve

set_option autoImplicit false

namespace DnsResponderFull

variable {M Z R B O S X : Type} {MI : responder.Memory M Z R B O S X}

/-- The records of the reply, without OPT. -/
def recordCount (rp : responder.write.Reply) : Nat := rp.answers.val + rp.authorities.val + rp.glue.val + rp.extra.val

/-- The sections have a row for each of `most` records, and one for OPT. -/
def Seats (MI : responder.Memory M Z R B O S X) (s : responder.Server M Z R B O S X) (most : Nat) : Prop :=
  ∃ rows, MI.coreconvertAsRefSelf_SectionsSliceRecordInst.as_ref s.arenas.sections = ok rows ∧ rows.length = most + 1

theorem Seats.frame {s s' : responder.Server M Z R B O S X} {most : Nat} (seats : Seats MI s most) (frame : DnsResponderBare.Frame MI s s') :
    Seats MI s' most := by
  obtain ⟨_, view, isLength⟩ := seats
  obtain ⟨_, _, _, frame⟩ := frame
  obtain ⟨rows, view, same⟩ := frame.sections _ view
  rw [frame.eq]
  exact ⟨rows, view, same.trans isLength⟩

theorem Seats.keeps {s s' : responder.Server M Z R B O S X} {most k : Nat} (seats : Seats MI s most) (keeps : Keeps MI k s s') :
    Seats MI s' most := seats.frame keeps.frame

theorem needed_eq (rp : responder.write.Reply) : needed rp = recordCount rp + 2 := by
  have := optRow_le rp
  simp only [needed, recordCount]
  omega

/-- When `push` fails, the reply is as it was and holds as many records as it may. -/
theorem push_full (law : DnsResponderArena.MemoryLawful MI) {s s' : responder.Server M Z R B O S X} {rp rp' : responder.write.Reply}
    {part : responder.resolve.Part} {rec : fictionet_proto_dns.dns_message.Record} {most : Nat} (seats : Seats MI s most)
    (run : responder.resolve.Server.push MI s rp part rec = ok (.Err (), s', rp')) : rp' = rp ∧ most ≤ recordCount rp := by
  obtain ⟨rows, view, len⟩ := seats
  have need := needed_eq rp
  cases (push_effect s rp part rec _ s' rp').mp run with
  | full view' _ over =>
    obtain rfl := DnsEffect.Lib.ok_inj (view.symm.trans view')
    exact ⟨rfl, by omega⟩
  | refused view' room at_ put =>
    obtain rfl := DnsEffect.Lib.ok_inj (view.symm.trans view')
    obtain ⟨_, _, lawful⟩ := law.sections s.arenas.sections
    cases (DnsEffect.Responder.Write.put_effect MI s _ rec false s').mp put with
    | outside mutable out =>
      have := slot_le rp part
      have := DnsEffect.Lib.ok_inj (lawful.as_mut.symm.trans mutable)
      have := DnsEffect.Lib.ok_inj (lawful.as_ref.symm.trans view)
      grind

/-- There was a seat for a record that `push` adds. -/
theorem push_ok {s s' : responder.Server M Z R B O S X} {rp rp' : responder.write.Reply} {part : responder.resolve.Part}
    {rec : fictionet_proto_dns.dns_message.Record} {most : Nat} (seats : Seats MI s most)
    (run : responder.resolve.Server.push MI s rp part rec = ok (.Ok (), s', rp')) : rp'.staged.val = rp.staged.val ∧ recordCount rp < most := by
  obtain ⟨rows, view, len⟩ := seats
  cases (push_effect _ _ part _ _ _ _).mp run with
  | pushed view' room _ _ more =>
    obtain rfl := DnsEffect.Lib.ok_inj (view.symm.trans view')
    rw [needed_eq] at room
    cases more <;> exact ⟨rfl, by omega⟩

/-- The octets are in the store. -/
def Stored (MI : responder.Memory M Z R B O S X) (s : responder.Server M Z R B O S X) (start len : Usize) : Prop :=
  ∃ octets, MI.coreconvertAsRefSelf_OctetsSliceU8Inst.as_ref s.arenas.octets = ok octets ∧ start.val + len.val ≤ octets.length

theorem Stored.keeps {s s' : responder.Server M Z R B O S X} {start len : Usize} {k : Nat} (stored : Stored MI s start len)
    (keeps : Keeps MI k s s') : Stored MI s' start len := by
  obtain ⟨_, _, at_⟩ := keeps
  rw [at_.eq]
  exact stored

/-- Octets of the store that fit in the stage are staged, and the reply has the same records. -/
theorem stage_octets_fits (law : DnsResponderArena.MemoryLawful MI) {s s' : responder.Server M Z R B O S X} {rp rp' : responder.write.Reply}
    {start len : Usize} {at_ : Option Usize} {size : Nat} (stage : StageLen MI s size) (stored : Stored MI s start len)
    (fits : rp.staged.val + len.val ≤ size) (run : responder.write.Server.stage_octets MI s rp start len = ok (at_, s', rp')) :
    at_.isSome ∧ rp'.staged.val = rp.staged.val + len.val ∧ recordCount rp' = recordCount rp := by
  obtain ⟨octets, read, inside⟩ := stored
  cases (DnsEffect.Responder.Write.stage_octets_effect MI s rp start len at_ s' rp').mp run with
  | copied _ _ _ grown => exact ⟨rfl, grown, rfl⟩
  | refused read' view copy =>
    obtain rfl := DnsEffect.Lib.ok_inj (read.symm.trans read')
    have length := stage _ (copy_keeps MI law s _ start len rp.staged 0 (Nat.zero_le _) view copy).2.2
    cases (DnsEffect.Responder.Names.copy_effect _ _ _ _ _ _ _).mp copy with
    | refused misfit => exact absurd ⟨inside, length ▸ fits⟩ misfit

/-- The octets that `add` stages for the owner of a row: none when the name is in the stage already. -/
def ownerLen (owner : responder.resolve.Owner) (row : responder.RecordRow) : Nat :=
  match owner with
  | .Own => row.owner_len.val
  | .Staged _ _ => 0

/-- When `add` fails though the stage has room for the row, the reply holds as many records as it may. -/
theorem add_full (law : DnsResponderArena.MemoryLawful MI) {s s' : responder.Server M Z R B O S X} {rp rp' : responder.write.Reply}
    {part : responder.resolve.Part} {i : Usize} {owner : responder.resolve.Owner} {row : responder.RecordRow} {most size : Nat}
    (seats : Seats MI s most) (stage : StageLen MI s size) (read : responder.store.Server.record MI s i = ok row)
    (ownerStored : Stored MI s row.owner row.owner_len) (dataStored : Stored MI s row.data row.data_len)
    (fits : rp.staged.val + ownerLen owner row + row.data_len.val ≤ size)
    (run : responder.resolve.Server.add MI s rp part i owner = ok (.Err (), s', rp')) :
    recordCount rp' = recordCount rp ∧ most ≤ recordCount rp := by
  have named {o s1 rp1} (named : Add.Named MI s rp row owner o s1 rp1) :
      o.isSome ∧ rp1.staged.val = rp.staged.val + ownerLen owner row ∧ recordCount rp1 = recordCount rp ∧ Keeps MI 0 s s1 := by
    have keeps := (named_moves MI law 0 size (Nat.zero_le _) stage named).keeps
    cases named with
    | own staged | ownFull staged =>
      obtain ⟨some_, grown, same⟩ := stage_octets_fits law stage ownerStored (Nat.le_of_add_right_le fits) staged
      first | exact ⟨rfl, grown, same, keeps⟩ | cases some_
    | staged => exact ⟨rfl, rfl, rfl, keeps⟩
  generalize result : core.result.Result.Err () = r at run
  cases (add_effect MI s rp part i owner r s' rp').mp run with
  | noOwner read' isNamed =>
    obtain rfl := DnsEffect.Lib.ok_inj (read.symm.trans read')
    cases (named isNamed).1
  | noData read' isNamed staged =>
    obtain rfl := DnsEffect.Lib.ok_inj (read.symm.trans read')
    obtain ⟨-, room, -, keeps⟩ := named isNamed
    cases (stage_octets_fits law (keeps.stageLen stage law) (dataStored.keeps keeps) (by omega) staged).1
  | @pushed _ _ _ _ _ _ _ _ _ _ _ _ r read' isNamed staged _ _ push =>
    obtain rfl := DnsEffect.Lib.ok_inj (read.symm.trans read')
    obtain ⟨-, room, same, keeps⟩ := named isNamed
    have moved := (stage_octets_moves MI law _ _ _ _ 0 (Nat.zero_le _) size (keeps.stageLen stage law) staged).1
    have staged := stage_octets_fits law (keeps.stageLen stage law) (dataStored.keeps keeps) (by omega) staged
    cases r with
    | Ok => cases result
    | Err =>
      obtain ⟨rfl, full⟩ := push_full law ((seats.keeps keeps).keeps moved.keeps) push
      exact ⟨staged.2.2.trans same, by omega⟩

/-- What `add` stages for a row that it adds. There was a seat for the record. -/
theorem add_ok (law : DnsResponderArena.MemoryLawful MI) {s s' : responder.Server M Z R B O S X} {rp rp' : responder.write.Reply}
    {part : responder.resolve.Part} {i d : Usize} {owner : responder.resolve.Owner} {row : responder.RecordRow} {most size : Nat}
    (seats : Seats MI s most) (stage : StageLen MI s size) (read : responder.store.Server.record MI s i = ok row)
    (run : responder.resolve.Server.add MI s rp part i owner = ok (.Ok d, s', rp')) :
    rp'.staged.val = rp.staged.val + ownerLen owner row + row.data_len.val ∧ recordCount rp < most := by
  have grown {s s' rp rp' start len at_} (run : responder.write.Server.stage_octets MI s rp start len = ok (some at_, s', rp')) :
      rp'.staged.val = rp.staged.val + len.val ∧ recordCount rp' = recordCount rp := by
    cases (DnsEffect.Responder.Write.stage_octets_effect MI s rp start len _ s' rp').mp run with
    | copied _ _ _ grown => exact ⟨grown, rfl⟩
  generalize result : core.result.Result.Ok d = r at run
  cases (add_effect MI s rp part i owner r s' rp').mp run with
  | noOwner | noData => cases result
  | @pushed _ _ _ _ _ _ _ _ _ _ _ _ r read' isNamed staged _ _ push =>
    obtain rfl := DnsEffect.Lib.ok_inj (read.symm.trans read')
    cases r with
    | Err => cases result
    | Ok =>
      have same := grown staged
      have named := (named_moves MI law 0 size (Nat.zero_le _) stage isNamed).keeps
      have data := (stage_octets_moves MI law _ _ _ _ 0 (Nat.zero_le _) size (named.stageLen stage law) staged).1
      obtain ⟨staged', room⟩ := push_ok ((seats.keeps named).keeps data.keeps) push
      cases isNamed with
      | own staged => have := grown staged; simp only [ownerLen] at *; constructor <;> omega
      | staged => simp only [ownerLen] at *; constructor <;> omega

end DnsResponderFull
