import SshRefines.QueueGlobal
import SshRefines.Open
import SshRefines.Retire

/-! # The peer's answer to one of our opens (RFC 4254 sections 5.1, 5.3)

Opens sit in the slot of their own number (`Wf.openingKeys`), so the spec's
search of the view for a sent, unanswered open numbered `id` is the open in
slot `id` when it is sent and unanswered (`sent_open_view`).
`sent_local_open` reads that slot (`sent_local_open_spec`), and removing the
slot's open is the spec's filter on the number (`drop_opening`).
`receive_open_failure_spec`: `receive_open_failure` is
`SshSpec.receiveOpenFailure` of the view. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_ssh

namespace SshRefines

open RingProofs View SlabProofs

variable {B N M A W : Type}

/-- The spec's test for a sent open still waiting for its answer. -/
def awaiting (o : engine.Opening B) : Bool := o.peer.isNone && o.sent

theorem any_eq_find {α : Type} (p : α → Bool) : ∀ l : List α, l.any p = (l.find? p).isSome
  | [] => rfl
  | x :: l => by cases hx : p x <;> simp [hx, any_eq_find p l]

/-- Every open of the view numbered `id` is the open in slot `id`. -/
theorem open_of_mem {m : Model B N M A} {c : SshSpec.Config} {s : engine.Ssh B W A N M}
    (wf : Wf s) {id : Std.U32} {x : SshSpec.Opening} (mem : x ∈ (view m c s).openings)
    (hx : x.localId = u32 id) : ∃ o, slotItem s.openings id.val = some o ∧ x = opening m o := by
  simp only [view, List.mem_map] at mem
  obtain ⟨o, mo, rfl⟩ := mem
  have slot := slot_of_mem_openings wf mo
  have same : o.id.val = id.val := u32_inj hx
  rw [same] at slot
  exact ⟨o, slot, rfl⟩

/-- RFC 4254 sections 5.1, 5.3: the sent, unanswered open numbered `id` in the
view is the open in slot `id`, when it is sent and unanswered. -/
theorem sent_open_view {m : Model B N M A} {c : SshSpec.Config} {s : engine.Ssh B W A N M}
    (wf : Wf s) (id : Std.U32) :
    (view m c s).openings.find? (fun o => o.localId == u32 id && o.peer.isNone && o.sent) =
      ((slotItem s.openings id.val).filter awaiting).map (opening m) := by
  cases hf : (view m c s).openings.find? (fun o => o.localId == u32 id && o.peer.isNone && o.sent)
    with
  | some x =>
    have px := List.find?_some hf
    have mem := List.mem_of_find?_eq_some hf
    simp only [Bool.and_eq_true, beq_iff_eq] at px
    obtain ⟨⟨hid, hpeer⟩, hsent⟩ := px
    obtain ⟨o, hs, rfl⟩ := open_of_mem wf mem hid
    have aw : awaiting o = true := by
      simp only [opening, Option.isNone_map] at hpeer hsent
      simp [awaiting, hpeer, hsent]
    simp [hs, Option.filter, aw]
  | none =>
    cases hs : slotItem s.openings id.val with
    | none => rfl
    | some o =>
      cases aw : awaiting o
      · simp [Option.filter, aw]
      · exfalso
        have mem : opening m o ∈ (view m c s).openings := by
          obtain ⟨ks, h⟩ := wf.openings
          obtain ⟨k, hk, _, _, ex⟩ := slotItem_some h hs
          simp only [view]
          exact List.mem_map_of_mem (ex ▸ List.getElem_mem hk)
        have oid : o.id.val = id.val := by
          obtain ⟨ks, h⟩ := wf.openings
          obtain ⟨k, hk, hk', at_, ex⟩ := slotItem_some h hs
          rw [← ex, own_of_keys h (·.id) wf.openingKeys k hk hk', at_]
        have := List.find?_eq_none.mp hf _ mem
        simp only [awaiting, Bool.and_eq_true, Option.isNone_iff_eq_none] at aw
        apply this
        simp [opening, aw.1, aw.2, UInt32.toNat_inj.mp (by rw [u32_toNat', u32_toNat', oid] :
          (u32 o.id).toNat = (u32 id).toNat)]

/-- `sent_local_open id` is the key `id` when slot `id` holds a sent,
unanswered open, and nothing otherwise. -/
theorem sent_local_open_spec (bi : world.Bytes B) (wi : world.World W B N M)
    (ai : world.Accounts A B) (s : engine.Ssh B W A N M) (id : Std.U32) :
    connection.Ssh.sent_local_open bi wi ai s id =
      ok (((slotItem s.openings id.val).filter awaiting).map (fun _ => UScalar.cast .Usize id)) := by
  have get := SlabProofs.get_spec s.openings (UScalar.cast .Usize id)
  rw [cast_usize_val] at get
  unfold connection.Ssh.sent_local_open
  simp only [lift, bind_ok, get]
  cases slotItem s.openings id.val with
  | none => rfl
  | some o =>
    cases hp : o.peer <;> cases hs : o.sent <;> simp [Option.filter, awaiting, hp, hs]

/-- Taking the open out of slot `id`: the view's opens lose the ones numbered
`id`, and the state stays well formed. -/
theorem drop_opening {m : Model B N M A} {s : engine.Ssh B W A N M} (wf : Wf s) {id : Std.U32}
    {o0 : engine.Opening B} (hs : slotItem s.openings id.val = some o0) :
    ∃ o', ring.Slab.remove s.openings (UScalar.cast .Usize id) = ok (some o0, o') ∧
      (slabList o').map (opening m) =
        ((slabList s.openings).map (opening m)).filter (fun x => x.localId != u32 id) ∧
      Wf { s with openings := o' } := by
  obtain ⟨oks, hoks⟩ := wf.openings
  obtain ⟨k, hk, hk', at_, ex⟩ := slotItem_some hoks hs
  obtain ⟨o', hrem, _, hrest⟩ := remove_spec hoks (UScalar.cast .Usize id)
  rw [cast_usize_val, hs] at hrem
  obtain ⟨h', oslots, _⟩ := hrest k hk' (by rw [cast_usize_val]; exact at_)
  have olist : slabList o' = (slabList s.openings).eraseIdx k := slabList_of_holds h'
  have oown := own_of_keys hoks (·.id) wf.openingKeys
  have oid : o0.id.val = id.val := by rw [← ex, oown k hk hk', at_]
  have odistinct : ∀ j (hj : j < (slabList s.openings).length), j ≠ k →
      (slabList s.openings)[j].id.val ≠ id.val := by
    intro j hj ne same
    have hj' : j < oks.length := by rw [hoks.2.1]; exact hj
    rw [oown j hj hj', ← at_] at same
    exact ne ((List.Nodup.getElem_inj_iff hoks.2.2.2.2.1).mp same)
  have idv0 : u32 o0.id = u32 id := UInt32.toNat_inj.mp (by rw [u32_toNat', u32_toNat', oid])
  refine ⟨o', hrem, ?_, ?_⟩
  · rw [olist, List.filter_map]
    congr 1
    symm
    apply filter_eq_eraseIdx _ _ k hk
    · simp [Function.comp, opening, ex, idv0]
    · intro j hj ne
      simp only [Function.comp, opening, bne_iff_ne, ne_eq]
      exact fun e => odistinct j hj ne (u32_inj e)
  · exact { wf with
      openings := slabWf_of_holds h'
      openingSlots := by rw [oslots]; exact wf.openingSlots
      caps := wf.caps.keep rfl rfl rfl rfl rfl rfl rfl rfl
      openingKeys := keys_of_own h' (·.id) (own_eraseIdx (·.id) hoks.2.1 oown k)
      disjoint := fun x mem o mo => wf.disjoint x mem o (by
        rw [olist] at mo; exact List.mem_of_mem_eraseIdx mo) }

/-- RFC 4254 sections 5.1, 5.3: `receive_open_failure` is
`SshSpec.receiveOpenFailure` of the view. A failure for a sent, unanswered
open releases its number with a notice; any other is a protocol error. -/
theorem receive_open_failure_spec (bi : world.Bytes B) (wi : world.World W B N M)
    (ai : world.Accounts A B) (m : Model B N M A) (c : SshSpec.Config)
    (s : engine.Ssh B W A N M) (wf : Wf s) (laws : Laws bi wi ai m c s.world)
    (out : (ringList s.output).length + 1 < s.output.slots.val.length)
    (notices : (ringList s.notices).length < s.notices.slots.val.length) (id reason : Std.U32) :
    ∃ s', connection.Ssh.receive_open_failure bi wi ai s id reason = ok s' ∧ Wf s' ∧
      Keeps s s' ∧
      view m c s' = SshSpec.receiveOpenFailure (view m c s) (u32 id) (u32 reason) := by
  have found := sent_open_view (m := m) (c := c) wf id
  have any : (view m c s).openings.any (fun o => o.localId == u32 id && o.peer.isNone && o.sent) =
      ((slotItem s.openings id.val).filter awaiting).isSome := by
    rw [any_eq_find, found, Option.isSome_map]
  unfold connection.Ssh.receive_open_failure SshSpec.receiveOpenFailure
  rw [sent_local_open_spec, any]
  simp only [bind_ok]
  cases hs : slotItem s.openings id.val with
  | none =>
    obtain ⟨s', h', w', k', v'⟩ := disconnect_spec bi wi ai m c s wf laws out notices
      engine.PROTOCOL_ERROR
    exact ⟨s', by simpa using h', w', k', by rw [v', protocol_error]; rfl⟩
  | some o0 =>
    cases aw : awaiting o0
    · obtain ⟨s', h', w', k', v'⟩ := disconnect_spec bi wi ai m c s wf laws out notices
        engine.PROTOCOL_ERROR
      exact ⟨s', by simpa [Option.filter, aw] using h', w', k', by rw [v', protocol_error]; simp [aw]⟩
    · obtain ⟨o', hrem, after, w1⟩ := drop_opening (m := m) wf hs
      obtain ⟨r', hp, hh, hl⟩ := push_spec s.notices _ wf.notices
        (types.Notice.OpenFailed id reason) notices
      refine ⟨{ s with openings := o', notices := r' }, ?_,
        { w1 with notices := ringWf_of_holds hh, caps := wf.caps.keep rfl rfl hl rfl rfl rfl rfl rfl },
        ⟨rfl, rfl⟩, ?_⟩
      · simp [Option.filter, aw, connection.Ssh.drop_openings, lift, hrem, hp]
      · have e1 : view m c { s with openings := o', notices := r' } =
            { view m c s with
              openings := (slabList o').map (opening m)
              notices := (ringList r').map (notice m) } := rfl
        rw [e1, after, ringList_of_holds hh]
        simp [Option.filter, aw, view, notice]

end SshRefines

#print axioms SshRefines.sent_open_view
#print axioms SshRefines.drop_opening
#print axioms SshRefines.receive_open_failure_spec
