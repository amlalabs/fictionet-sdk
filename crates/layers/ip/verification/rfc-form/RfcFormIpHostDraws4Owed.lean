import RfcFormIpHostDraws4

/-! What each event of `HostStep` does to the messages owed (`State.owed`), as
`Draws4.next` reads it: most keep them, an event that makes messages owed puts
them at the back, `out` takes the first, `outUnsent` and `outTooBig` take it with
the rest of its datagram, and the link's notices keep some of them in order with the same octets. -/

open Machines

namespace FictionetSpec.Ip.Host.Whole

theorem owed_send4 (H : Hosts) (ch : Choices) (q q' : State) (now clockMs : Nat) (req : Send)
    (r : Ipv4SendResult) (frames : List StackBoundary.Frame) (u : StackBoundary.SendResult)
    (h : HostStep H ch q (.send4 now clockMs req r frames u) q') : q'.owed = q.owed := by
  simp only [HostStep, Step] at h
  obtain ⟨-, paths, -, -, -, -, rfl⟩ := h
  rfl

theorem owed_out (H : Hosts) (ch : Choices) (q q' : State) (now : Nat) (f : StackBoundary.Frame)
    (h : HostStep H ch q (.out now f) q') : q.owed = f :: q'.owed := by
  simp only [HostStep, Step] at h
  obtain ⟨rest, paths, ho, -, -, -, -, -, hif⟩ := h
  split at hif
  · subst hif
    exact ho
  · obtain ⟨d, -, -, rfl⟩ := hif
    exact ho

theorem owed_outUnsent (H : Hosts) (ch : Choices) (q q' : State) (f : StackBoundary.Frame)
    (why : StackBoundary.SendRefusal) (h : HostStep H ch q (.outUnsent f why) q') :
    ∃ rest, q.owed = f :: rest ∧ q'.owed = rest.dropWhile laterFragment := by
  simp only [HostStep, Step] at h
  obtain ⟨rest, ho, -, rfl⟩ := h
  exact ⟨rest, ho, rfl⟩

theorem owed_outTooBig (H : Hosts) (ch : Choices) (q q' : State) (now : Nat)
    (f : StackBoundary.Frame) (h : HostStep H ch q (.outTooBig now f) q') :
    ∃ rest, q.owed = f :: rest ∧ q'.owed = rest.dropWhile laterFragment := by
  simp only [HostStep, Step] at h
  obtain ⟨rest, ho, -, -, rfl⟩ := h
  exact ⟨rest, ho, rfl⟩

theorem owed_linkUnreachable (H : Hosts) (ch : Choices) (q q' : State) (nextHop : List UInt8) (silent : Bool)
    (h : HostStep H ch q (.linkUnreachable nextHop silent) q') :
    q'.owed = q.owed.filter (fun f => decide (f.nextHop ≠ nextHop)) := by
  simp only [HostStep, Step] at h
  obtain ⟨-, _, -, rfl⟩ := h
  rfl

theorem owed_linkMtu (H : Hosts) (ch : Choices) (q q' : State) (l : StackBoundary.LinkParameters)
    (h : HostStep H ch q (.linkMtu l) q') :
    (l.router = q.six.router ∧ q'.owed = q.owed) ∨
      (l.router ≠ q.six.router ∧ EachOwed (Revalidated6 (H.now q') q'.paths) q.owed q'.owed) := by
  simp only [HostStep, Reconfigured] at h
  rcases h with ⟨he, rfl⟩ | ⟨hn, owed', hr, rfl⟩
  · exact Or.inl ⟨he, rfl⟩
  · exact Or.inr ⟨hn, hr⟩

theorem owed_linkAddress (H : Hosts) (ch : Choices) (q q' : State) (r : StackBoundary.AddressReport)
    (h : HostStep H ch q (.linkAddress r) q') :
    ((q.six.report r).configured = q.six.configured ∧ q'.owed = q.owed) ∨
      ((q.six.report r).configured ≠ q.six.configured ∧
        EachOwed (Revalidated6 (H.now q') q'.paths) q.owed q'.owed) := by
  simp only [HostStep, Reconfigured] at h
  rcases h with ⟨he, rfl⟩ | ⟨hn, owed', hr, rfl⟩
  · exact Or.inl ⟨he, rfl⟩
  · exact Or.inr ⟨hn, hr⟩

theorem owed_setGateway4 (H : Hosts) (ch : Choices) (q q' : State) (gateway : Option (List UInt8))
    (learned : Option TakenRedirect) (h : HostStep H ch q (.setGateway4 gateway learned) q') :
    EachOwed (Revalidated4 (H.now q') q'.paths) q.owed q'.owed := by
  simp only [HostStep, GatewaySet4] at h
  obtain ⟨routes, owed', -, hr, rfl⟩ := h
  exact hr

/-- A Redirect moves messages and changes no octet of one. -/
theorem Rerouted.bytes {cfg : HostConfig} {st : HostPaths} {owed owed' : List StackBoundary.Frame}
    (moved : Rerouted cfg st owed owed') :
    List.Forall₂ (fun f g : StackBoundary.Frame => g.bytes = f.bytes) owed owed' := by
  obtain ⟨others, rfl, moved⟩ := moved
  conv => arg 2; rw [← List.takeWhile_append_dropWhile (p := laterFragment) (l := owed)]
  exact List.rel_append (R := fun f g : StackBoundary.Frame => g.bytes = f.bytes) (List.forall₂_same.mpr fun _ _ => rfl)
    (moved.imp fun _ _ same => same.1)

theorem owed_icmp4 (H : Hosts) (ch : Choices) (q q' : State) (now : Nat) (p : List UInt8)
    (link : StackBoundary.LinkCast) (out : Upward) (act : Icmp4Action) (owe : List StackBoundary.Frame)
    (h : HostStep H ch q (.icmp4 now p link out act owe) q') :
    ∃ X, List.Forall₂ (fun f g : StackBoundary.Frame => g.bytes = f.bytes) q.owed X ∧
      q'.owed = X ++ owe := by
  simp only [HostStep, Step] at h
  obtain ⟨-, -, -, paths, owed', -, hr, rfl⟩ := h
  exact ⟨owed', hr.bytes, rfl⟩

theorem owed_completeReasmIcmp4 (H : Hosts) (ch : Choices) (q q' : State) (now : Nat) (k : Key)
    (full : List UInt8) (link : StackBoundary.LinkCast) (out : Upward) (act : Icmp4Action)
    (owe : List StackBoundary.Frame)
    (h : HostStep H ch q (.completeReasmIcmp4 now k full link out act owe) q') :
    ∃ X, List.Forall₂ (fun f g : StackBoundary.Frame => g.bytes = f.bytes) q.owed X ∧
      q'.owed = X ++ owe := by
  simp only [HostStep, Step] at h
  obtain ⟨r, n, z, body, code, -, -, -, -, -, -, -, -, -, -, -, paths, owed', -, hr, rfl⟩ := h
  exact ⟨owed', hr.bytes, rfl⟩

theorem owed_recv4 (H : Hosts) (ch : Choices) (q q' : State) (p : List UInt8) (link : StackBoundary.LinkCast) (out : Upward)
    (h : HostStep H ch q (.recv4 p link out) q') : q'.owed = q.owed := by
  cases q
  cases q'
  simp [HostStep, Step, Hosts.now, FragDrop4, Unplaced, State.taken, State.waiting, State.messages] at h
  grind

theorem owed_recv6 (H : Hosts) (ch : Choices) (q q' : State) (p : List UInt8) (group : Bool) (out : Upward)
    (h : HostStep H ch q (.recv6 p group out) q') : q'.owed = q.owed := by
  cases q
  cases q'
  simp [HostStep, Step, Hosts.now] at h
  grind

theorem owed_reject6 (H : Hosts) (ch : Choices) (q q' : State) (now : Nat) (p : List UInt8) (group : Bool) (e : Ipv6Error) (owe : Option StackBoundary.Frame)
    (h : HostStep H ch q (.reject6 now p group e owe) q') : q'.owed = q.owed ++ owe.toList := by
  cases q
  cases q'
  simp [HostStep, Step, Hosts.now, State.owe] at h
  grind

theorem owed_icmp6 (H : Hosts) (ch : Choices) (q q' : State) (now : Nat) (p : List UInt8) (group : Bool) (out : Upward) (act : Icmp6Action) (owe : List StackBoundary.Frame)
    (h : HostStep H ch q (.icmp6 now p group out act owe) q') : q'.owed = q.owed ++ owe := by
  cases q
  cases q'
  simp [HostStep, Step, Hosts.now, State.cfg6] at h
  grind

theorem owed_handBack4 (H : Hosts) (ch : Choices) (q q' : State) (now : Nat) (p : List UInt8) (link : StackBoundary.LinkCast) (why : HandBack) (owe : List StackBoundary.Frame)
    (h : HostStep H ch q (.handBack4 now p link why owe) q') : q'.owed = q.owed ++ owe := by
  cases q
  cases q'
  simp [HostStep, Step, Hosts.now] at h
  grind

theorem owed_handBack6 (H : Hosts) (ch : Choices) (q q' : State) (now : Nat) (p : List UInt8) (link : StackBoundary.LinkCast) (why : HandBack) (owe : Option StackBoundary.Frame)
    (h : HostStep H ch q (.handBack6 now p link why owe) q') : q'.owed = q.owed ++ owe.toList := by
  cases q
  cases q'
  simp [HostStep, Step, Hosts.now, State.owe] at h
  grind

theorem owed_send4Unsent (H : Hosts) (ch : Choices) (q q' : State) (now : Nat) (clockMs : Nat) (req : SendRequest) (why : StackBoundary.SendRefusal) (nextHop : List UInt8) (bytes : Nat) (tos : Nat)
    (h : HostStep H ch q (.send4Unsent now clockMs req why nextHop bytes tos) q') : q'.owed = q.owed := by
  cases q
  cases q'
  simp [HostStep, Step, Hosts.now] at h
  grind

theorem owed_send4Refused (H : Hosts) (ch : Choices) (q q' : State) (now : Nat) (clockMs : Nat) (req : SendRequest) (why : StackBoundary.SendRefusal)
    (h : HostStep H ch q (.send4Refused now clockMs req why) q') : q'.owed = q.owed := by
  cases q
  cases q'
  simp [HostStep, Step, Hosts.now] at h
  grind

theorem owed_send6 (H : Hosts) (ch : Choices) (q q' : State) (now : Nat) (req : Send) (frames : List StackBoundary.Frame) (u : StackBoundary.SendResult)
    (h : HostStep H ch q (.send6 now req frames u) q') : q'.owed = q.owed := by
  cases q
  cases q'
  simp [HostStep, Step, Hosts.now, State.cfg6] at h
  grind

theorem owed_send6Unsent (H : Hosts) (ch : Choices) (q q' : State) (now : Nat) (req : SendRequest) (why : StackBoundary.SendRefusal) (nextHop : List UInt8) (bytes : Nat) (tos : Nat)
    (h : HostStep H ch q (.send6Unsent now req why nextHop bytes tos) q') : q'.owed = q.owed := by
  cases q
  cases q'
  simp [HostStep, Step, Hosts.now, State.cfg6] at h
  grind

theorem owed_send6Refused (H : Hosts) (ch : Choices) (q q' : State) (req : SendRequest) (why : StackBoundary.SendRefusal)
    (h : HostStep H ch q (.send6Refused req why) q') : q'.owed = q.owed := by
  cases q
  cases q'
  simp [HostStep, Step, Hosts.now, State.cfg6] at h
  grind

theorem owed_errorBack (H : Hosts) (ch : Choices) (q q' : State) (protocol : Nat) (e : Error)
    (h : HostStep H ch q (.errorBack protocol e) q') : q'.owed = q.owed := by
  cases q
  cases q'
  simp [HostStep, Step] at h
  grind

theorem owed_frag4 (H : Hosts) (ch : Choices) (q q' : State) (now : Nat) (p : List UInt8) (link : StackBoundary.LinkCast)
    (h : HostStep H ch q (.frag4 now p link) q') : q'.owed = q.owed := by
  cases q
  cases q'
  simp [HostStep, Step, Hosts.now] at h
  grind

theorem owed_discardOverlap4 (H : Hosts) (ch : Choices) (q q' : State) (now : Nat) (p : List UInt8) (link : StackBoundary.LinkCast)
    (h : HostStep H ch q (.discardOverlap4 now p link) q') : q'.owed = q.owed := by
  cases q
  cases q'
  simp [HostStep, Step, Hosts.now] at h
  grind

theorem owed_completeReasm4 (H : Hosts) (ch : Choices) (q q' : State) (k : Key) (full : List UInt8) (link : StackBoundary.LinkCast) (out : Upward)
    (h : HostStep H ch q (.completeReasm4 k full link out) q') : q'.owed = q.owed := by
  cases q
  cases q'
  simp [HostStep, Step, Hosts.now] at h
  grind

theorem owed_dropReasm4 (H : Hosts) (ch : Choices) (q q' : State) (k : Key)
    (h : HostStep H ch q (.dropReasm4 k) q') : q'.owed = q.owed := by
  cases q
  cases q'
  simp [HostStep, Step, Hosts.now] at h
  grind

theorem owed_expireReasm4 (H : Hosts) (ch : Choices) (q q' : State) (now : Nat) (k : Key) (owe : List StackBoundary.Frame)
    (h : HostStep H ch q (.expireReasm4 now k owe) q') : q'.owed = q.owed ++ owe := by
  cases q
  cases q'
  simp [HostStep, Step, Hosts.now] at h
  grind

theorem owed_frag6 (H : Hosts) (ch : Choices) (q q' : State) (now : Nat) (p : List UInt8) (group : Bool) (position : Nat) (field : Nat)
    (h : HostStep H ch q (.frag6 now p group position field) q') : q'.owed = q.owed := by
  cases q
  cases q'
  simp [HostStep, Step, Hosts.now, Queued6] at h
  grind

theorem owed_completeReasm6 (H : Hosts) (ch : Choices) (q q' : State) (k : Key) (full : List UInt8) (group : Bool) (out : Upward)
    (h : HostStep H ch q (.completeReasm6 k full group out) q') : q'.owed = q.owed := by
  cases q
  cases q'
  simp [HostStep, Step, Hosts.now] at h
  grind

theorem owed_completeReasmIcmp6 (H : Hosts) (ch : Choices) (q q' : State) (now : Nat) (k : Key) (full : List UInt8) (group : Bool) (out : Upward) (act : Icmp6Action) (owe : List StackBoundary.Frame)
    (h : HostStep H ch q (.completeReasmIcmp6 now k full group out act owe) q') : q'.owed = q.owed ++ owe := by
  cases q
  cases q'
  simp [HostStep, Step, Hosts.now, State.cfg6] at h
  grind

theorem owed_completeReasmFrag6 (H : Hosts) (ch : Choices) (q q' : State) (now : Nat) (k : Key) (full : List UInt8) (group : Bool) (position : Nat) (field : Nat)
    (h : HostStep H ch q (.completeReasmFrag6 now k full group position field) q') : q'.owed = q.owed := by
  cases q
  cases q'
  simp [HostStep, Step, Hosts.now, Queued6] at h
  grind

theorem owed_completeReasmReject6 (H : Hosts) (ch : Choices) (q q' : State) (now : Nat) (k : Key) (full : List UInt8) (group : Bool) (e : Ipv6Error) (owe : Option StackBoundary.Frame)
    (h : HostStep H ch q (.completeReasmReject6 now k full group e owe) q') : q'.owed = q.owed ++ owe.toList := by
  cases q
  cases q'
  simp [HostStep, Step, Hosts.now, State.owe] at h
  grind

theorem owed_dropReasm6 (H : Hosts) (ch : Choices) (q q' : State) (k : Key)
    (h : HostStep H ch q (.dropReasm6 k) q') : q'.owed = q.owed := by
  cases q
  cases q'
  simp [HostStep, Step, Hosts.now] at h
  grind

theorem owed_releaseHeld (H : Hosts) (ch : Choices) (q q' : State) (now : Nat) (k : Key) (packet4 : Option (List UInt8 × StackBoundary.LinkCast))
    (h : HostStep H ch q (.releaseHeld now k packet4) q') : q'.owed = q.owed := by
  cases q
  cases q'
  simp [HostStep, Step, Hosts.now, State.cfg6, HeldReleased, HeldReleasedCache4] at h
  grind

theorem owed_expireReasm6 (H : Hosts) (ch : Choices) (q q' : State) (now : Nat) (k : Key) (owe : Option StackBoundary.Frame)
    (h : HostStep H ch q (.expireReasm6 now k owe) q') : q'.owed = q.owed ++ owe.toList := by
  cases q
  cases q'
  simp [HostStep, Step, Hosts.now, State.owe] at h
  grind

theorem owed_advice (H : Hosts) (ch : Choices) (q q' : State) (sense : Advice) (k : PathKey)
    (h : HostStep H ch q (.advice sense k) q') : q'.owed = q.owed := by
  cases q
  cases q'
  simp [HostStep, Step, Hosts.now] at h
  grind

theorem owed_linkFailure (H : Hosts) (ch : Choices) (q q' : State) (f : StackBoundary.LinkFailure)
    (h : HostStep H ch q (.linkFailure f) q') : q'.owed = q.owed := by
  cases q
  cases q'
  simp [HostStep, Step] at h
  grind

theorem owed_raise (H : Hosts) (ch : Choices) (q q' : State) (now : Nat) (k : PathKey) (pmtu : Nat)
    (h : HostStep H ch q (.raise now k pmtu) q') : q'.owed = q.owed := by
  cases q
  cases q'
  simp [HostStep, Step, Hosts.now, State.cfg6] at h
  grind

theorem owed_forget (H : Hosts) (ch : Choices) (q q' : State) (now : Nat) (k : PathKey)
    (h : HostStep H ch q (.forget now k) q') : q'.owed = q.owed := by
  cases q
  cases q'
  simp [HostStep, Step, Hosts.now] at h
  grind

theorem owed_maxSizes (H : Hosts) (ch : Choices) (q q' : State) (k : PathKey) (mmsR : Nat) (mmsS : Nat)
    (h : HostStep H ch q (.maxSizes k mmsR mmsS) q') : q'.owed = q.owed := by
  cases q
  cases q'
  simp [HostStep, Step, Hosts.now] at h
  grind

theorem owed_setAcquiring4 (H : Hosts) (ch : Choices) (q q' : State) (acquiring : Bool)
    (h : HostStep H ch q (.setAcquiring4 acquiring) q') : q'.owed = q.owed := by
  cases q
  cases q'
  simp [HostStep, Step] at h
  grind

theorem owed_setLoopback (H : Hosts) (ch : Choices) (q q' : State) (loopback : Bool)
    (h : HostStep H ch q (.setLoopback loopback) q') : q'.owed = q.owed := by
  cases q
  cases q'
  simp [HostStep, Step] at h
  grind

theorem owed_setReassemblyTimeout (H : Hosts) (ch : Choices) (q q' : State) (ms : Nat) (ok : Bool)
    (h : HostStep H ch q (.setReassemblyTimeout ms ok) q') : q'.owed = q.owed := by
  cases q
  cases q'
  simp [HostStep, Step, Hosts.now] at h
  grind

theorem owed_setAnyIp (H : Hosts) (ch : Choices) (q q' : State) (on : Bool)
    (h : HostStep H ch q (.setAnyIp on) q') : q'.owed = q.owed := by
  cases q
  cases q'
  simp [HostStep, Step] at h
  grind

theorem owed_pathTooBig (H : Hosts) (ch : Choices) (q q' : State) (now : Nat) (r : PathReport)
    (h : HostStep H ch q (.pathTooBig now r) q') : q'.owed = q.owed := by
  cases q
  cases q'
  simp [HostStep, Step, Hosts.now, PathReported] at h
  grind

theorem owed_age (H : Hosts) (ch : Choices) (q q' : State) (now : Nat) (keep4 : Nat → Bool) (keep6 : PathEntry → Bool)
    (h : HostStep H ch q (.age now keep4 keep6) q') : q'.owed = q.owed := by
  cases q
  cases q'
  simp [HostStep, Step, Aged] at h
  grind

theorem owed_refused (H : Hosts) (ch : Choices) (q q' : State) (lost : Lost) (no : Machines.Storage.Refusal)
    (h : HostStep H ch q (.refused lost no) q') : q'.owed = q.owed := by
  cases q
  cases q'
  cases lost <;> simp [HostStep, Loses, Step, State.full] at h <;> grind

end FictionetSpec.Ip.Host.Whole
