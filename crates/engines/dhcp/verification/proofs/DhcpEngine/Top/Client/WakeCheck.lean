import DhcpEngine.Lemmas.Client.Cmd.Send
import DhcpEngine.Lemmas.Client.Steps.Fire
import DhcpEngine.Top.Client.Check

/-! # A wake that starts again from zero past the clock's end fails -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp fictionet_proto_dhcp
open DhcpEngineCheck DhcpEngineRfc

namespace DhcpClientCheck

/-- `Client.wake` with a sum that starts again from zero past the end of the clock. -/
def wrappingWake {B M O Q V W S : Type} (_asRef : core.convert.AsRef B (Slice U8))
    (_cl : core.clone.Clone B) (_inst : Memory M B O Q V W S) (c : Client B M O Q V W S) :
    Result (Option fictionet_core.Time) :=
  ok ((DhcpClientTimers.wakeOf c).map fun w =>
    ⟨⟨BitVec.ofNat _ ((c.config.opened_ms.val + w.val) * 1000)⟩⟩)

/-- What a DHCPINFORM leaves in a client just made: a wait of 3 to 5 seconds. -/
theorem inform_waits {opened : fictionet_core.Time}
    {c c' : Client (Slice U8) Own Offers Outputs Values Vendors Values}
    {address : core.net.ip_addr.Ipv4Addr}
    (made : builder.Builder.build_in sampleMemory (sampleBuilder 2#u8) opened builderArenas =
      ok (.Ok c))
    (queue : Queued sampleMemory 8 c.outputs [])
    (run : clPublic sliceAsRef sliceClone sampleMemory zeroEntropy c ()
      (.Command (.Inform address)) = ok (.Consumed, c')) :
    c'.config.opened_ms.val = opened.micros.val / 1000 ∧
      ∃ w, DhcpClientTimers.wakeOf c' = some w ∧ 3000 ≤ w.val ∧ w.val ≤ 5000 := by
  obtain ⟨_, _, new, origin⟩ := DhcpEffect.build_in_ok (block_lawful _) (block_lawful _) made
  obtain ⟨⟨answer, after⟩, given, same⟩ := DhcpEffect.bind_eq_ok.mp run
  obtain rfl : after = c' := congrArg Prod.snd (Library.ok_inj same)
  have consumed : answer = .Consumed := by
    cases answer <;> first | rfl | cases congrArg Prod.fst (Library.ok_inj same)
  subst consumed
  cases (DhcpEffect.command_effect ..).mp given with
  | consumed _ _ applied pump =>
    cases (DhcpEffect.apply_effect ..).mp applied with
    | inform _ _ start =>
      obtain ⟨r⟩ := DhcpClientView.start_inform_of_ok sliceAsRef sliceClone sampleMemory
        zeroEntropy () c _ address [] queue (by decide) (by simp [new.entropy_index]) start
      have next := r.next_at_val
      have now : c.now.val = 0 := by rw [new.now]; rfl
      rw [r.client_eq] at pump
      obtain rfl := DhcpEffect.ok_inj (pump.symm.trans (DhcpEngineClient.pump_idle _ _ _ _ _ _
        (DhcpClientView.timer_none_of _ _ _ _ new.lease new.candidate (by simp) fun t waits => by
          obtain rfl := Option.some.inj waits
          dsimp only
          omega)))
      refine ⟨origin, r.next_at, ?_, by omega, by omega⟩
      simp [DhcpClientTimers.wakeOf, DhcpClientTimers.leaseWakeOf, DhcpClientTimers.idleWakeOf,
        new.lease, new.candidate, Machines.earliest]

theorem refutes_wrap : ¬ (clRunsRfc clPublic @wrappingWake) := by
  intro claim
  obtain ⟨c, made, queue⟩ := build_ok 2#u8 ⟨core.num.U64.MAX⟩
  obtain ⟨c', run⟩ := inform_runs made queue
  obtain ⟨origin, w, wake, least, most⟩ := inform_waits made queue run
  obtain ⟨-, _, -, -, after⟩ := claim sliceAsRef sliceClone sampleMemory zeroEntropy
    (block_lawful _) (block_lawful _) (block_lawful _) (block_lawful _) (block_lawful _) clone_law
    _ _ _ c made () 1 (fun i => Nat.casesOn i c fun _ => c')
    (fun _ => .Command (.Inform (DhcpAddress.addr 167772162#u32))) (fun _ => .Consumed) rfl
    (fun i first => by obtain rfl := Nat.lt_one_iff.mp first; exact run) (fun _ _ => trivial)
    (fun _ _ _ _ received => by cases received)
  have early := (after 1 le_rfl).2 _ (by
    show ok ((DhcpClientTimers.wakeOf c').map _) = _
    rw [wake]
    rfl)
  clear claim after
  change min ((core.num.U64.MAX.val / 1000 + c'.now.val) * 1000) U64.max ≤
    (c'.config.opened_ms.val + w.val) * 1000 % 2 ^ 64 at early
  have last : core.num.U64.MAX.val = 18446744073709551615 := rfl
  dsimp only at origin
  rw [origin, last, U64.max_eq] at early
  have wraps : (18446744073709551615 / 1000 + w.val) * 1000 / 2 ^ 64 = 1 := by omega
  omega

end DhcpClientCheck
