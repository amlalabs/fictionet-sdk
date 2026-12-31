import StackProofs.Top.Accept.BootstrapHeld
import StackProofs.Top.Accept.UdpNamedLookup
import StackProofs.Top.Accept.UdpNamesHeld

/-! # A row that may send from 0.0.0.0 is one the program has the permission for

`PermitsHeld state g`: where the row of a UDP socket of the program holds the permission, the ledger says so. Every
public call keeps it (`PermitsHeld.step`). -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

variable {p : PublicProfile} {before after : p.State} {o : Offsets} {s : Settings} {g told : Program}
  {r r' more : Records} {m next : PublicModel p} {seen : List (PublicObservation p)} {one : Step}
  {call : PublicCall p before after} {tcpNow : Nat}

def PermitsHeld (state : p.State) (g : Program) : Prop :=
  ∀ h ∈ g.udps, ∀ slot : Usize, slot.val = h.row.val → ∀ port, PublicHolds p state.sockets port slot →
    g.permitted h = true

/-- A permission gives no other row one. -/
private theorem permit_back {handle : sockets.UdpHandle} {now : p.Sockets} {slot : Usize} {port : U16}
    (native : UdpPermitCall p.udp before.sockets handle (.Ok ()) now) (holds : PublicHolds p now port slot) :
    slot.val = handle.row.val ∨ PublicHolds p before.sockets port slot := by
  obtain ⟨new, read, is_, boot⟩ := holds
  cases native with
  | again _ _ _ rows => exact .inr ⟨new, (rows.rows slot).symm.trans read, is_, boot⟩
  | fresh named _ _ count revoke rows =>
    obtain ⟨kept, boots⟩ := udpRowsRechecked_of_fresh p.storage.udpLayer count revoke rows
    obtain ⟨old, was, same, _⟩ := kept.back p.storage.udpLayer.rows read
    have boots := (boots slot old new was read).symm.trans boot
    split at boots
    · rename_i here; exact .inl (here ▸ (udp_selected named).1)
    · exact .inr ⟨old, was, by rw [← is_, same], boots⟩

/-- **After every public call.** -/
theorem PermitsHeld.step (held : PermitsHeld before g) (reached : PublicReached p before m)
    (program : ProgramOf o s before g r) (names : UdpNamesHeld before g) (valid : call.Valid p m next seen)
    (saw : call.Saw m next seen) (there : PublicReached p after next) (shown : StepOf call one)
    (tells : TellsOne o s r more g told one) : PermitsHeld after (told.after o s one (r.and more) more tcpNow) := by
  intro h mine slot row port holds
  change h ∈ told.udps at mine
  change told.permitted h = true
  have udp := tells.2.1
  by_cases asks : asksPermission (shownBy call) = false
  · have holds_ := valid.holds_back saw reached there asks holds
    cases renamed : renames one.call with
    | true =>
      rcases renames_cases renamed with ⟨_, k, is⟩ | ⟨_, _, is⟩ | ⟨k, is⟩ <;> rw [is] at udp
      · obtain ⟨-, -, -, free, -, _, -, rfl⟩ := udp
        by_cases same : h = k
        · subst same
          obtain ⟨_, read, port_, _⟩ := id holds_
          have none_ := (udpNameAt_of read).symm.trans
            (names.free slot fun k mine at_ => free k mine (UScalar.eq_of_val_eq (at_.symm.trans row)))
          exact (reached.held_port holds_ (port_.symm.trans (Prod.mk.inj (Library.ok_inj none_)).2)).elim
        · simpa [Program.withoutUdp, put, same] using
            held h ((List.mem_cons.mp mine).resolve_left same) slot row port holds_
      · obtain ⟨-, -, -, _, _, -, -, -, -, -, rfl⟩ := udp; exact held h mine slot row port holds_
      · obtain ⟨-, -, rfl, -⟩ := udp
        obtain ⟨mine, other⟩ : h ∈ g.udps ∧ h ≠ k := by simpa [Program.withoutUdp] using mine
        simpa [Program.withoutUdp, put, other] using held h mine slot row port holds_
    | false =>
      rw [(tells.sameUdpNames renamed).1] at mine
      have was := held h mine slot row port holds_
      cases on : permits one.call with
      | false => rwa [tells.samePermits renamed on]
      | true =>
        rw [shown.said] at udp on
        cases call with
        | permitBootstrap => cases asks
        | endBootstrap handle _ answer _ ran =>
          cases answer with
          | Err _ => cases on
          | Ok _ =>
            obtain ⟨-, -, -, -, rfl⟩ := udp
            by_cases same : h = handle
            · subst same
              obtain ⟨_, read, _, boot⟩ := holds
              cases socketSet_end_ipv4_bootstrap_call p.storage.udpLayer.rows p.storage.udpEntries ran with
              | noRow selected missing =>
                obtain rfl := UScalar.eq_of_val_eq (row.trans selected.row.symm)
                cases Library.ok_inj (read.symm.trans missing)
              | ended selected rows =>
                obtain rfl := UScalar.eq_of_val_eq (row.trans selected.row.symm)
                cases Library.ok_inj (read.symm.trans rows.wrote)
                cases boot
            · simpa [put, same] using was
        | _ => cases on
  · cases call with
    | permitBootstrap handle _ answer _ ran =>
      rw [shown.said] at udp
      have native := socketSet_permit_ipv4_bootstrap_call p.storage.udpLayer.rows ran
      cases answer with
      | Err _ =>
        obtain rfl := udp.2.2.1
        cases native <;> exact held h mine slot row port holds
      | Ok _ =>
        obtain ⟨-, -, has, -, rfl⟩ := udp
        by_cases same : h = handle
        · simp [put, same]
        · have holds := (permit_back native holds).resolve_left fun at_ =>
            same (program.udp_row_unique mine has (row.symm.trans at_))
          simpa [put, same] using held h mine slot row port holds
    | _ => exact (asks rfl).elim

#print axioms PermitsHeld.step

end StackAccept
