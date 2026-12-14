import UdpLayer.Inv.CallRel
import UdpLayer.Lemmas.Bridge
import UdpLayer.Step.Arrive
import UdpLayer.Step.Bind
import UdpLayer.Step.Boot
import UdpLayer.Step.Close
import UdpLayer.Step.Deferred
import UdpLayer.Step.Emit
import UdpLayer.Step.New
import UdpLayer.Step.Prepare
import UdpLayer.Step.Pull
import UdpLayer.Step.Query
import UdpLayer.Step.Receive
import UdpLayer.Step.Recoverable
import UdpLayer.Step.Send
import UdpLayer.Step.Unsent
import UdpLayer.Step.Wake
import UdpLayer.Lemmas.Rfc.Notation
import UdpLayer.Lemmas.Rfc.SendQueue
import LayerDeferred
import UdpLayer.Lemmas.NoHangs.Measure

/-! # The UDP layer in the call form

The top theorem of `layers/udp` (`udp_meets_rfc`): the translated UDP layer
(`FictionetLayerUdp`) meets `rfc/udp` (`Udp.Host.form`) in the call form
(`Machines.Calls.MeetsRfc`), from any state built by the translated constructor
`Udp.new`, for every lawful storage instance (`Machines.Storage.SliceLawful`,
`Machines.Storage.RowsLawful`), with an API admitting every call
(`admits := fun _ _ => True`), the shared reading `Udp.Host.udpReading`,
and `backUp := fun _ _ => True` (any upper-layer refusal of an asynchronous
upcall is handled by `Takes.refused`).

* `pads_nothing`: UDP's header answers no least length beyond its own, in
  every state (`Calls.PadsNothing`), which the joins need of every layer
  above the link. UDP takes no unit from above through the trait (its
  request is core's `NoUnit`, which has no value), so it never answers a
  header at all.
* `udp_meets_rfc`: `Machines.Calls.MeetsRfc` against `Udp.Host.form` with
  bound `Udp.maxLength`, passing both `#rfc_acceptance` and `#stack_shape`
  (Checks B and C). -/

open Aeneas Aeneas.Std Result fictionet_layer_udp UdpLayerRfc UdpLayerSim UdpQueue
open Machines Machines.Calls

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace UdpLayerTop

variable {X M P R AD : Type} (mem : memory.Memory X M P R AD)

/-- UDP pads nothing behind it: no request reaches its `header`. -/
theorem pads_nothing
    (Pr : Udp X M P R AD → Prop) :
    PadsNothing
      (Udp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8FromUdpUsizeSharedASliceU8IcmpMessagePortUnreachableDatagramSharedASliceU8RecvErrorNoUnitIpSendU32TupleSendRefusalTuple
        mem) Pr :=
  fun _ _ rq _ _ _ => nomatch rq

#print axioms pads_nothing

/-- The concrete call relation retained for composition with IP. -/
theorem udp_meets_rfc_with_relation
    (hM : Machines.Storage.SliceLawful mem.coreconvertAsRefSelf_MetaSliceMetaInst
      mem.coreconvertAsMutSelf_MetaSliceMetaInst)
    (hP : Machines.Storage.SliceLawful mem.coreconvertAsRefSelf_PayloadSliceU8Inst
      mem.coreconvertAsMutSelf_PayloadSliceU8Inst)
    (hRows : Machines.Storage.RowsLawful mem.fictionet_corelayerRowsSelf_RowsSocketInst)
    (config : memory.Config) (host : memory.HostConfig) (arenas : memory.Arenas X M P R AD)
    (s₀ : Udp X M P R AD)
    (start : Udp.new mem config host arenas = ok (some s₀)) :
    let v4 := Udp.Host.readOr ((fun a => a.val) <$> mem.AddressListInst.ipv4 arenas.addresses) []
    let v6 := Udp.Host.readOr ((fun a => a.val) <$> mem.AddressListInst.ipv6 arenas.addresses) []
    let s4 := Udp.Host.readOr (source4_of mem.AddressListInst host.source4 arenas.addresses) host.source4
    ∃ (c : Cfg) (n : Usize) (facts : Udp.Host.Facts),
      facts = Udp.Host.udpLayerFacts s4 host.source6 v4 v6 host.size4_max host.size6_max
        config.payload_bytes host.ephemeral_key
        (Udp.Host.udpSlotCount mem.fictionet_corelayerRowsSelf_RowsSocketInst arenas.rows)
        ephemeral_draw ∧
      facts.sendFacts = sendFactsOf c ∧
      c.slotCount = Udp.Host.udpSlotCount mem.fictionet_corelayerRowsSelf_RowsSocketInst arenas.rows ∧
      (∃ q, CallRel mem c facts n s₀ [] [] q) ∧
      MeetsRfc
        (Udp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8FromUdpUsizeSharedASliceU8IcmpMessagePortUnreachableDatagramSharedASliceU8RecvErrorNoUnitIpSendU32TupleSendRefusalTuple
          mem)
        ({ call := fun s now qy => do
             let (x, s', out') ← Udp.call mem s now qy.1 qy.2
             ok ((x, out'), s')
           admits := fun _ _ => True } :
          Api (Udp X M P R AD)
            (fictionet_interface_datagrams_with_ports.ToUdp Usize (Slice U8) × Slice U8)
            (Option (fictionet_interface_datagrams_with_ports.FromUdp Usize Usize
              fictionet_interface_datagrams.IcmpMessage) × Slice U8))
        (Udp.Host.form fictionet_interface_datagrams.IcmpMessage facts)
        Udp.Host.udpReading
        Udp.maxLength
        Udp.Host.udpBack
        (fun _ _ => True)
        (fun s l h => ∃ q, CallRel mem c facts n s l h q)
        (arrivalEvidence := some Udp.Host.udpArrivalEvidence) := by
  have captured := new_configures_bootstrap mem config host arenas s₀ start
  rcases mem with mem
  set b := s₀.bootstrap.mode
  have hb : mem.BOOTSTRAP = ok b := captured
  intro v4 v6 s4
  have hM' : Lawful mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst :=
    Lawful.of_chain hM
  have hP' : Lawful mem.coreconvertAsRefSelf_PayloadSliceU8Inst mem.coreconvertAsMutSelf_PayloadSliceU8Inst :=
    Lawful.of_chain hP
  obtain ⟨hagree, hwrite, hpast, hnone⟩ := hRows
  have hRows' : RowsOk mem.fictionet_corelayerRowsSelf_RowsSocketInst :=
    { law := RowsLaw.of_chain _ ⟨hagree, hwrite⟩, past := hpast, none_back := hnone }
  obtain ⟨n, hcfg, hsim0, hreads, _⟩ := new_sim mem hRows' config host arenas s₀ hb start
  set ad : UdpEffect.AddressLists :=
    { v4 := Udp.Host.readOr (mem.AddressListInst.ipv4 arenas.addresses) (Slice.new U32),
      v6 := Udp.Host.readOr (mem.AddressListInst.ipv6 arenas.addresses) (Slice.new U128),
      any_ip := Udp.Host.readOr (mem.AddressListInst.any_ip arenas.addresses) false } with haddef
  have hv4eq : v4 = ad.v4.val := by
    show Udp.Host.readOr ((fun a => a.val) <$> mem.AddressListInst.ipv4 arenas.addresses) [] = _
    rw [hreads.ipv4]
    exact Udp.Host.readOr_ok _ (by
      rw [show (ok ad.v4 : Result _) = pure ad.v4 from rfl, map_pure]; rfl)
  have hv6eq : v6 = ad.v6.val := by
    show Udp.Host.readOr ((fun a => a.val) <$> mem.AddressListInst.ipv6 arenas.addresses) [] = _
    rw [hreads.ipv6]
    exact Udp.Host.readOr_ok _ (by
      rw [show (ok ad.v6 : Result _) = pure ad.v6 from rfl, map_pure]; rfl)
  rw [hv4eq, hv6eq]
  set c : Cfg :=
    { s4 := s4, s6 := host.source6, z4 := host.size4_max, z6 := host.size6_max,
      cap := config.payload_bytes.val, ephemeralKey := host.ephemeral_key,
      slotCount := Udp.Host.udpSlotCount mem.fictionet_corelayerRowsSelf_RowsSocketInst arenas.rows,
      addrs := ad, boot := b }
    with hcdef
  set facts : Udp.Host.Facts :=
    Udp.Host.udpLayerFacts s4 host.source6 ad.v4.val ad.v6.val
      host.size4_max host.size6_max
      config.payload_bytes host.ephemeral_key (Udp.Host.udpSlotCount mem.fictionet_corelayerRowsSelf_RowsSocketInst arenas.rows)
      ephemeral_draw with hfactsdef
  have hlf := udpLayerFacts_eq mem.fictionet_corelayerRowsSelf_RowsSocketInst config host arenas s4 ad b
  have hf_set := hlf.settings
  have hf_sbuf := hlf.send_buffer
  have hf_mopt := hlf.max_send_options
  have hf_maxp := hlf.max_ports
  have hf_hosts := hlf.host_addresses
  have hf_tp := hlf.send_tunnel_ports
  have hf_frag := hlf.local_fragmentation
  have hf_send := hlf.send_facts
  have hf_view := hlf.host
  have hf_ef := hlf.ephemeral
  have hf_draw := hlf.ephemeral_draw
  have hcoh : facts.Coherent :=
    factsCoherent_of_cfg hcfg facts hf_set hf_sbuf hf_mopt hf_hosts hf_tp hf_frag
      hf_send hf_view (by rw [hf_ef]; exact ephemeralFacts_permitted)
      (fun k ports req => by rw [hf_ef, hf_draw]; exact ephemeralDrawOf_valid c.ephemeralKey k ports req)
  refine ⟨c,n,facts,rfl,hf_send,rfl,?_,?_⟩
  · refine ⟨{ host := { ports := [] }, sending := [], errors := [] },
      { run := Rfc.Runs.nil ⟨hcoh, rfl⟩,
        kept :=
          { allowed := ⟨_, Rfc.Runs.nil ⟨hcoh, rfl⟩⟩, below := rfl, above := rfl,
            up := .nil, down := .nil },
        sim := hsim0 }⟩
  · refine
      { kept := fun ⟨_, r⟩ => r.kept
        arrive := ?_
        call := ?_
        pull := ?_
        header := fun rq _ => nomatch rq
        want := fun _ rq _ => nomatch rq
        prepare := ?_
        unblocked := fun ⟨q, r⟩ => by
          obtain ⟨s', hunb, hsim'⟩ := unblocked_sim mem hRows' r.sim
          exact ⟨s', hunb, q, { r with sim := hsim' }⟩
        wake := ?_
        progress := ?_ }
    · -- arrive
      intro s l h now b ⟨q, { run := hrun, kept := hk, sim := hsim }⟩ received
      obtain ⟨a, s', hres⟩ :=
        arrive_sim mem hM' hP' hRows' hcfg hsim now b facts hf_set hf_hosts hf_tp received
      have harr := hres.arrive
      have hneHeld := hres.not_held
      have hhands := hres.hands
      obtain ⟨ev, q', hev⟩ := hres.event
      have hfact := hev.factual
      have hstep := hev.step
      have hbel := hev.below
      have habv := hev.above
      have hup := hev.up
      have hdn := hev.down
      have hsim' := hev.sim
      have hrun' := Rfc.Runs.snoc hrun ⟨hfact, hstep⟩
      let xs : List (Calls.Ev Bl Ab fictionet_core.layer.NoUnit Ur Rd Rf Qy An Nr) :=
        .below b :: answer a
      have htb : [ev].flatMap Udp.Host.Ev.below = tookBelow Udp.Host.udpReading h xs := by
        have hta : tookBelow Udp.Host.udpReading (h ++ [.below b]) (answer a) = [] := by
          cases a <;> rfl
        simp only [xs, List.flatMap_cons, List.flatMap_nil, List.append_nil, hbel, tookBelow,
          hta, udpReading_below_eq]
      have hta : [ev].flatMap Udp.Host.Ev.above = tookAbove Udp.Host.udpReading h xs := by
        have hta' : tookAbove Udp.Host.udpReading (h ++ [.below b]) (answer a) = [] := by
          cases a <;> rfl
        simp only [xs, List.flatMap_cons, List.flatMap_nil, List.append_nil, habv, tookAbove, hta']
      have hup' : List.Forall₂ Udp.Host.udpReading.up (ups xs) ([ev].flatMap Udp.Host.Ev.up) := by
        have hu1 : ups xs = (match (generalizing := false) a with | .Up x => [.record x] | _ => []) := by
          cases a <;> rfl
        rw [hu1, List.flatMap_cons, List.flatMap_nil, List.append_nil]
        exact hup.imp (fun x y hxy => (udpReading_up_iff x y).2 hxy)
      have hdn' : List.Forall₂ Udp.Host.udpReading.down (downs xs) ([ev].flatMap Udp.Host.Ev.down) := by
        have hd1 : downs xs = (match (generalizing := false) a with | .Refused f => [.refusal f] | _ => []) := by
          cases a <;> rfl
        rw [hd1, List.flatMap_cons, List.flatMap_nil, List.append_nil]
        exact hdn.imp (fun x y hxy => (udpReading_down_iff x y).2 hxy)
      have hups_eq : ups (h ++ xs) =
          ups h ++ (match (generalizing := false) a with | .Up x => [.record x] | _ => []) := by
        rw [ups_append]; congr 1; cases a <;> rfl
      have hk' := kept_step hrun hk (RunSteps.cons hfact hstep .nil) htb hta hup' hdn'
      have hsim'' : Sim mem c s' q' (ups (h ++ xs)) n := by
        rw [hups_eq]; exact hsim'
      have hhands' : Hands Udp.Host.udpBack b a := hhands
      refine ⟨a, s', harr, hhands', Or.inl ⟨[ev], fun _ => ⟨q', { run := hrun', kept := hk', sim := hsim'' }⟩,
        (fun _ _ _ ht => nomatch ht),
        (fun _ => recoverable_udp hRows' facts hf_send hrun' hsim'' _),
        (fun hH => absurd hH hneHeld),
        fun x _ why _ => ?_⟩⟩
      have hfact_ref : (Udp.Host.Ev.upperRefusal : Udp.Host.Ev Msg).Factual facts q' := trivial
      have hrstep_ref : Udp.Host.RunStep (Message := Msg) q' .upperRefusal q' := rfl
      have hrun'' := Rfc.Runs.snoc hrun' ⟨hfact_ref, hrstep_ref⟩
      have hk'' : Kept (Udp.Host.form Msg facts) Udp.Host.udpReading
          ((l ++ [ev]) ++ [.upperRefusal]) ((h ++ xs) ++ [.above (.refusal why)]) :=
        kept_step hrun' hk' (RunSteps.cons hfact_ref hrstep_ref .nil)
          rfl rfl .nil .nil
      have hsim''' : Sim mem c s' q' (ups ((h ++ xs) ++ [.above (.refusal why)])) n := by
        rw [ups_append, show ups (Bl := Bl) (Ab := Ab) (Rq := fictionet_core.layer.NoUnit) (Ur := Ur)
            (Rd := Rd) (Rf := Rf) (Q := Qy) (A := An) (N := Nr) [.above (.refusal why)] = [] from rfl,
          List.append_nil]
        exact hsim''
      exact ⟨s', [.upperRefusal], rfl, ⟨q', { run := hrun'', kept := hk'', sim := hsim''' }⟩,
        (fun _ _ _ ht => nomatch ht),
        (fun _ => recoverable_udp hRows' facts hf_send hrun'' hsim''' _)⟩
    · -- call
      intro s l h now qy _ ⟨q, { run := hrun, kept := hk, sim := hsim }⟩
      rcases qy with ⟨cmd, out⟩
      have hups_call : ∀ x out',
          ups (h ++ [.above (.call (cmd, out)), .up (.answer (x, out'))]) =
            ups h ++ [.answer (x, out')] := fun x out' => by
        rw [ups_append]; rfl
      cases cmd with
      | Bind req =>
        set d0 : Udp.Ephemeral.Draw := ephemeralDrawOf c.ephemeralKey q.ephemeralBinds q.host.ports (bindOf req)
        obtain ⟨x, s', hres⟩ :=
          bind_sim mem hM' hRows' hcfg hsim now req out
        have hcall := hres.returns
        obtain ⟨r, host', hev⟩ := hres.after
        have hstep := hev.step
        have hans := hev.answer
        have hsim' := hev.sim
        set ev : Udp.Host.Ev Msg :=
          .step (.bind (hostAddressesOf c) ephemeralFacts d0 (bindOf req) (some c.slotCount)) (.bind r)
        set q' : Udp.Host.Run :=
          { q with host := host',
                   ephemeralBinds := Udp.Host.nextEphemeralBinds (Message := Msg) q.ephemeralBinds
                     (.bind (hostAddressesOf c) ephemeralFacts d0 (bindOf req) (some c.slotCount)) (.bind r) }
        have hfact : ev.Factual facts q :=
          ⟨hf_hosts.symm, hf_ef.symm, by rw [hf_draw], hf_maxp.symm⟩
        have hrstep : Udp.Host.RunStep (Message := Msg) q ev q' :=
          (Udp.Host.runStep_step_iff.mpr { send_error_room := (fun _ h => by cases h), unreachable := (fun _ _ _ h => by cases h), step := hstep, sending := rfl, errors := rfl, ephemeral_binds := rfl })
        have hrun' := Rfc.Runs.snoc hrun ⟨hfact, hrstep⟩
        have hk' : Kept (Udp.Host.form Msg facts) Udp.Host.udpReading (l ++ [ev])
            (h ++ [.above (.call (.Bind req, out)), .up (.answer (x, out))]) :=
          kept_step hrun hk (RunSteps.cons hfact hrstep .nil)
            rfl
            (by simp only [ev, Udp.Host.Ev.above, List.flatMap_cons, List.flatMap_nil,
              List.append_nil, tookAbove, udpReading_above_call_eq, callOf])
            (.cons ((udpReading_up_iff _ _).2 hans) .nil)
            .nil
        have hsim'' : Sim mem c s' q'
            (ups (h ++ [.above (.call (.Bind req, out)), .up (.answer (x, out))])) n := by
          rw [hups_call]; exact hsim'
        refine ⟨(x, out), s', [ev], (by dsimp only; rw [hcall]; simp only [bind_ok]; rfl),
          ⟨q', { run := hrun', kept := hk', sim := hsim'' }⟩,
          (fun _ _ _ ht => nomatch ht),
          (fun _ => recoverable_udp hRows' facts hf_send hrun' hsim'' _)⟩
      | Close hd =>
        obtain ⟨x, s', hres⟩ :=
          close_sim mem hRows' hsim now hd out
        have hcall := hres.returns
        obtain ⟨host', hev⟩ := hres.after
        have hstep := hev.step
        have hans := hev.answer
        have hsim' := hev.sim
        set ev : Udp.Host.Ev Msg := .step (.close (handlePort (ups h) hd)) .closed
        have hfact : ev.Factual facts q := trivial
        have hrstep : Udp.Host.RunStep (Message := Msg) q ev { q with host := host' } :=
          (Udp.Host.runStep_step_iff.mpr { send_error_room := (fun _ h => by cases h), unreachable := (fun _ _ _ h => by cases h), step := hstep, sending := rfl, errors := rfl, ephemeral_binds := rfl })
        have hrun' := Rfc.Runs.snoc hrun ⟨hfact, hrstep⟩
        have hk' : Kept (Udp.Host.form Msg facts) Udp.Host.udpReading (l ++ [ev])
            (h ++ [.above (.call (.Close hd, out)), .up (.answer (x, out))]) :=
          kept_step hrun hk (RunSteps.cons hfact hrstep .nil)
            rfl
            (by simp only [ev, Udp.Host.Ev.above, List.flatMap_cons, List.flatMap_nil,
              List.append_nil, tookAbove, udpReading_above_call_eq, callOf])
            (.cons ((udpReading_up_iff _ _).2 hans) .nil)
            .nil
        have hsim'' : Sim mem c s' { q with host := host' }
            (ups (h ++ [.above (.call (.Close hd, out)), .up (.answer (x, out))])) n := by
          rw [hups_call]; exact hsim'
        refine ⟨(x, out), s', [ev], (by dsimp only; rw [hcall]; simp only [bind_ok]; rfl),
          ⟨{ q with host := host' }, { run := hrun', kept := hk', sim := hsim'' }⟩,
          (fun _ _ _ ht => nomatch ht),
          (fun _ => recoverable_udp hRows' facts hf_send hrun' hsim'' _)⟩
      | PermitBootstrap hd =>
        obtain ⟨x, s', hres⟩ :=
          permit_sim mem hRows' hsim now hd out
        have hcall := hres.returns
        obtain ⟨r, host', hev, _⟩ := hres.after
        have hstep := hev.step
        have hans := hev.answer
        have hsim' := hev.sim
        set ev : Udp.Host.Ev Msg := .step (.permitBootstrap (handlePort (ups h) hd)) (.bootstrap r)
        have hfact : ev.Factual facts q := trivial
        have hrstep : Udp.Host.RunStep (Message := Msg) q ev { q with host := host' } :=
          (Udp.Host.runStep_step_iff.mpr { send_error_room := (fun _ h => by cases h), unreachable := (fun _ _ _ h => by cases h), step := hstep, sending := rfl, errors := rfl, ephemeral_binds := rfl })
        have hrun' := Rfc.Runs.snoc hrun ⟨hfact, hrstep⟩
        have hk' : Kept (Udp.Host.form Msg facts) Udp.Host.udpReading (l ++ [ev])
            (h ++ [.above (.call (.PermitBootstrap hd, out)), .up (.answer (x, out))]) :=
          kept_step hrun hk (RunSteps.cons hfact hrstep .nil)
            rfl
            (by simp only [ev, Udp.Host.Ev.above, List.flatMap_cons, List.flatMap_nil,
              List.append_nil, tookAbove, udpReading_above_call_eq, callOf])
            (.cons ((udpReading_up_iff _ _).2 hans) .nil)
            .nil
        have hsim'' : Sim mem c s' { q with host := host' }
            (ups (h ++ [.above (.call (.PermitBootstrap hd, out)), .up (.answer (x, out))])) n := by
          rw [hups_call]; exact hsim'
        refine ⟨(x, out), s', [ev], (by dsimp only; rw [hcall]; simp only [bind_ok]; rfl),
          ⟨{ q with host := host' }, { run := hrun', kept := hk', sim := hsim'' }⟩,
          (fun _ _ _ ht => nomatch ht),
          (fun _ => recoverable_udp hRows' facts hf_send hrun' hsim'' _)⟩
      | EndBootstrap hd =>
        obtain ⟨x, s', hres⟩ :=
          end_sim mem hRows' hsim now hd out
        have hcall := hres.returns
        obtain ⟨host', hev, _⟩ := hres.after
        have hstep := hev.step
        have hans := hev.answer
        have hsim' := hev.sim
        set ev : Udp.Host.Ev Msg := .step (.endBootstrap (handlePort (ups h) hd)) (.bootstrap .ended)
        have hfact : ev.Factual facts q := trivial
        have hrstep : Udp.Host.RunStep (Message := Msg) q ev { q with host := host' } :=
          (Udp.Host.runStep_step_iff.mpr { send_error_room := (fun _ h => by cases h), unreachable := (fun _ _ _ h => by cases h), step := hstep, sending := rfl, errors := rfl, ephemeral_binds := rfl })
        have hrun' := Rfc.Runs.snoc hrun ⟨hfact, hrstep⟩
        have hk' : Kept (Udp.Host.form Msg facts) Udp.Host.udpReading (l ++ [ev])
            (h ++ [.above (.call (.EndBootstrap hd, out)), .up (.answer (x, out))]) :=
          kept_step hrun hk (RunSteps.cons hfact hrstep .nil)
            rfl
            (by simp only [ev, Udp.Host.Ev.above, List.flatMap_cons, List.flatMap_nil,
              List.append_nil, tookAbove, udpReading_above_call_eq, callOf])
            (.cons ((udpReading_up_iff _ _).2 hans) .nil)
            .nil
        have hsim'' : Sim mem c s' { q with host := host' }
            (ups (h ++ [.above (.call (.EndBootstrap hd, out)), .up (.answer (x, out))])) n := by
          rw [hups_call]; exact hsim'
        refine ⟨(x, out), s', [ev], (by dsimp only; rw [hcall]; simp only [bind_ok]; rfl),
          ⟨{ q with host := host' }, { run := hrun', kept := hk', sim := hsim'' }⟩,
          (fun _ _ _ ht => nomatch ht),
          (fun _ => recoverable_udp hRows' facts hf_send hrun' hsim'' _)⟩
      | Receive hd =>
        obtain ⟨x, s', out', hres⟩ :=
          receive_sim mem hRows' hsim now hd out
        have hcall := hres.returns
        obtain ⟨r, host', hev, _⟩ := hres.after
        have hstep := hev.step
        have hans := hev.answer
        have hsim' := hev.sim
        set ev : Udp.Host.Ev Msg := .step (.receive (handlePort (ups h) hd) (some out.length)) r
        have hfact : ev.Factual facts q := trivial
        have hrstep : Udp.Host.RunStep (Message := Msg) q ev { q with host := host' } :=
          (Udp.Host.runStep_step_iff.mpr { send_error_room := (fun _ h => by cases h), unreachable := (fun _ _ _ h => by cases h), step := hstep, sending := rfl, errors := rfl, ephemeral_binds := rfl })
        have hrun' := Rfc.Runs.snoc hrun ⟨hfact, hrstep⟩
        have hk' : Kept (Udp.Host.form Msg facts) Udp.Host.udpReading (l ++ [ev])
            (h ++ [.above (.call (.Receive hd, out)), .up (.answer (x, out'))]) :=
          kept_step hrun hk (RunSteps.cons hfact hrstep .nil)
            rfl
            (by simp only [ev, Udp.Host.Ev.above, List.flatMap_cons, List.flatMap_nil,
              List.append_nil, tookAbove, udpReading_above_call_eq, callOf])
            (.cons ((udpReading_up_iff _ _).2 hans) .nil)
            .nil
        have hsim'' : Sim mem c s' { q with host := host' }
            (ups (h ++ [.above (.call (.Receive hd, out)), .up (.answer (x, out'))])) n := by
          rw [hups_call]; exact hsim'
        refine ⟨(x, out'), s', [ev], (by dsimp only; rw [hcall]; simp only [bind_ok]; rfl),
          ⟨{ q with host := host' }, { run := hrun', kept := hk', sim := hsim'' }⟩,
          (fun _ _ _ ht => nomatch ht),
          (fun _ => recoverable_udp hRows' facts hf_send hrun' hsim'' _)⟩
      | Query qy =>
        obtain ⟨x, s', hres⟩ :=
          query_sim mem hcfg hsim now qy out
        have hcall := hres.returns
        obtain ⟨r, hev⟩ := hres.after
        have hstep := hev.step
        have hans := hev.answer
        have hsim' := hev.sim
        set ev : Udp.Host.Ev Msg := .step (.query (hostViewOf c) (queryOf qy)) (.reply r)
        have hfact : ev.Factual facts q := hf_view.symm
        have hrstep : Udp.Host.RunStep (Message := Msg) q ev q :=
          (Udp.Host.runStep_step_iff.mpr { send_error_room := (fun _ h => by cases h), unreachable := (fun _ _ _ h => by cases h), step := hstep, sending := rfl, errors := rfl, ephemeral_binds := rfl })
        have hrun' := Rfc.Runs.snoc hrun ⟨hfact, hrstep⟩
        have hk' : Kept (Udp.Host.form Msg facts) Udp.Host.udpReading (l ++ [ev])
            (h ++ [.above (.call (.Query qy, out)), .up (.answer (x, out))]) :=
          kept_step hrun hk (RunSteps.cons hfact hrstep .nil)
            rfl
            (by simp only [ev, Udp.Host.Ev.above, List.flatMap_cons, List.flatMap_nil,
              List.append_nil, tookAbove, udpReading_above_call_eq, callOf])
            (.cons ((udpReading_up_iff _ _).2 hans) .nil)
            .nil
        have hsim'' : Sim mem c s' q
            (ups (h ++ [.above (.call (.Query qy, out)), .up (.answer (x, out))])) n := by
          rw [hups_call]; exact hsim'
        refine ⟨(x, out), s', [ev], (by dsimp only; rw [hcall]; simp only [bind_ok]; rfl),
          ⟨q, { run := hrun', kept := hk', sim := hsim'' }⟩,
          (fun _ _ _ ht => nomatch ht),
          (fun _ => recoverable_udp hRows' facts hf_send hrun' hsim'' _)⟩
      | Send req =>
        obtain ⟨x, s', hres⟩ :=
          send_sim mem hM' hP' hRows' hcfg hsim now req out facts hf_send hf_maxp
        have hcall := hres.returns
        obtain ⟨ev, q', hev⟩ := hres.after
        have hfact := hev.factual
        have hstep := hev.step
        have hbel := hev.below
        have habv := hev.above
        have hup := hev.up
        have hdn := hev.down
        have hsim' := hev.sim
        have hrun' := Rfc.Runs.snoc hrun ⟨hfact, hstep⟩
        have hk' : Kept (Udp.Host.form Msg facts) Udp.Host.udpReading (l ++ [ev])
            (h ++ [.above (.call (.Send req, out)), .up (.answer (x, out))]) :=
          kept_step hrun hk (RunSteps.cons hfact hstep .nil)
            (by simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, hbel, tookBelow])
            (by simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, habv, tookAbove,
              udpReading_above_call_eq, callOf])
            (by
              have hup0 : ups (Bl := Bl) (Ab := Ab) (Rq := fictionet_core.layer.NoUnit) (Ur := Ur)
                  (Rd := Rd) (Rf := Rf) (Q := Qy) (A := An) (N := Nr)
                  [.above (.call (.Send req, out)), .up (.answer (x, out))] =
                [(x, out)].map Told.answer := rfl
              rw [hup0, List.forall₂_map_left_iff]
              simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
              exact hup.imp (fun a u h => (udpReading_up_iff (.answer a) u).2 h))
            (by simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, hdn, downs]; exact .nil)
        have hsim'' : Sim mem c s' q'
            (ups (h ++ [.above (.call (.Send req, out)), .up (.answer (x, out))])) n := by
          rw [hups_call]; exact hsim'
        refine ⟨(x, out), s', [ev], (by dsimp only; rw [hcall]; simp only [bind_ok]; rfl),
          ⟨q', { run := hrun', kept := hk', sim := hsim'' }⟩,
          (fun _ _ _ ht => nomatch ht),
          (fun _ => recoverable_udp hRows' facts hf_send hrun' hsim'' _)⟩
    · -- pull
      intro s l h now ⟨q, { run := hrun, kept := hk, sim := hsim }⟩
      obtain ⟨p, s', hres⟩ :=
        pull_sim mem hM' hRows' hsim now facts hf_send
      have hpull := hres.returns
      obtain ⟨es, q', hev⟩ := hres.after
      have hfacts := hev.factual
      have hstep := hev.steps
      have hbel := hev.below
      have habv := hev.above
      have hup := hev.up
      have hdn := hev.down
      have hsim' := hev.sim
      have hsteps : RunSteps facts q es q' := by
        cases hstep with
        | none => exact .nil
        | one e q' hs1 => exact .cons (hfacts e List.mem_cons_self) hs1 .nil
      have hrun' := runs_of_runSteps hrun hsteps
      let px : List (Calls.Ev Bl Ab fictionet_core.layer.NoUnit Ur Rd Rf Qy An Nr) := pulled p
      have htb : es.flatMap Udp.Host.Ev.below = tookBelow Udp.Host.udpReading h px := by
        rw [hbel]; cases p <;> rfl
      have hta : es.flatMap Udp.Host.Ev.above = tookAbove Udp.Host.udpReading h px := by
        rw [habv]; cases p <;> rfl
      have hup' : List.Forall₂ Udp.Host.udpReading.up (ups px) (es.flatMap Udp.Host.Ev.up) := by
        have hu1 : ups px = (match (generalizing := false) p with | .Up x => [.record x] | _ => []) := by
          cases p <;> rfl
        rw [hu1]
        exact hup.imp (fun x y hxy => (udpReading_up_iff x y).2 hxy)
      have hdn' : List.Forall₂ Udp.Host.udpReading.down (downs px) (es.flatMap Udp.Host.Ev.down) := by
        have hd1 : downs px = [] := by cases p <;> rfl
        rw [hd1, hdn]; exact .nil
      have hk' := kept_step hrun hk hsteps htb hta hup' hdn'
      have hups_eq : ups (h ++ px) =
          ups h ++ (match (generalizing := false) p with | .Up x => [.record x] | _ => []) := by
        rw [ups_append]; congr 1; cases p <;> rfl
      have hsim'' : Sim mem c s' q' (ups (h ++ px)) n := by
        rw [hups_eq]; exact hsim'
      refine ⟨p, s', es, hpull, ⟨q', { run := hrun', kept := hk', sim := hsim'' }⟩,
        (fun _ _ _ ht => nomatch ht),
        (fun _ => recoverable_udp hRows' facts hf_send hrun' hsim'' _),
        fun x hp why _ => ?_⟩
      subst hp
      have hfact_ref : (Udp.Host.Ev.upperRefusal : Udp.Host.Ev Msg).Factual facts q' := trivial
      have hrstep_ref : Udp.Host.RunStep (Message := Msg) q' .upperRefusal q' := rfl
      have hrun'' := Rfc.Runs.snoc hrun' ⟨hfact_ref, hrstep_ref⟩
      have hpx_eq : h ++ [.up (.record x), .above (.refusal why)] =
          (h ++ px) ++ [.above (.refusal why)] := by
        simp [px, pulled, List.append_assoc]
      have hk'' : Kept (Udp.Host.form Msg facts) Udp.Host.udpReading
          ((l ++ es) ++ [.upperRefusal]) (h ++ [.up (.record x), .above (.refusal why)]) := by
        rw [hpx_eq]
        exact kept_step hrun' hk' (RunSteps.cons hfact_ref hrstep_ref .nil)
          rfl rfl .nil .nil
      have hsim''' : Sim mem c s' q'
          (ups (h ++ [.up (.record x), .above (.refusal why)])) n := by
        rw [hpx_eq, ups_append,
          show ups (Bl := Bl) (Ab := Ab) (Rq := fictionet_core.layer.NoUnit) (Ur := Ur)
            (Rd := Rd) (Rf := Rf) (Q := Qy) (A := An) (N := Nr) [.above (.refusal why)] = [] from rfl,
          List.append_nil]
        exact hsim''
      exact ⟨s', [.upperRefusal], rfl, ⟨q', { run := hrun'', kept := hk'', sim := hsim''' }⟩,
        (fun _ _ _ ht => nomatch ht),
        (fun _ => recoverable_udp hRows' facts hf_send hrun'' hsim''' _)⟩
    · -- prepare
      intro s l h now ⟨q, { run := hrun, kept := hk, sim := hsim }⟩
      refine Machines.Calls.prepare_of_plain (Rel := fun s l h => ∃ q, CallRel mem c facts n s l h q) (r := Udp.Host.form Msg facts) (sizedDown := fun _ _ => True) (fun _ h => h) ?_ ?_
      · intro _ _ _ t hrel'
        obtain ⟨q', r'⟩ := hrel'
        have kept' := r'.kept.deferred (fun _ => rfl) (now := t)
        have sim' := r'.sim
        rw [← ups_deferred _ t] at sim'
        exact ⟨q', { r' with kept := kept', sim := sim' }⟩
      obtain ⟨o, s1, hres⟩ :=
        prepare_sim mem hM' hRows' hsim now
      have hprep := hres.prepare
      have hsim1 := hres.sim
      have hnone := hres.idle
      have hsome := hres.ready
      have hrun1 : Rfc.Runs (fun q : Udp.Host.Run => facts.Coherent ∧ q = { host := { ports := [] } })
          (fun q e q' => e.Factual facts q ∧ Udp.Host.RunStep (Message := Msg) q e q') (l ++ []) q := by
        rw [List.append_nil]; exact hrun
      have hk1 : Kept (Udp.Host.form Msg facts) Udp.Host.udpReading (l ++ []) h := by
        rw [List.append_nil]; exact hk
      refine ⟨o, s1, [], hprep, ⟨q, { run := hrun1, kept := hk1, sim := hsim1 }⟩,
        (fun _ _ _ ht => nomatch ht),
        fun hdh ho => ?_,
        fun ho => ⟨fun _ => recoverable_udp hRows' facts hf_send hrun1 hsim1 _,
          fun hpullN => ⟨fun _ _ _ hdue => hdue, fun w hwake hwmax _ => ?_⟩⟩⟩
      · obtain ⟨hle, hready⟩ := hsome hdh ho
        refine ⟨hle, trivial, (fun _ => recoverable_udp hRows' facts hf_send hrun1 hsim1 _),
          ?_, ?_, ?_⟩
        · -- emit
          intro out hout
          obtain ⟨s2, out', hres⟩ :=
            emit_sim mem hRows' hsim1 hready now out hout facts hf_send
          have hemit := hres.returns
          obtain ⟨ev, q2, hev⟩ := hres.after
          have hout' := hev.length
          have hfact := hev.factual
          have hstep := hev.step
          have hbe := hev.below
          have hae := hev.above
          have hue := hev.up
          have hde := hev.down
          have hsim2 := hev.sim
          have hrun2 := Rfc.Runs.snoc hrun1 ⟨hfact, hstep⟩
          have hk2 : Kept (Udp.Host.form Msg facts) Udp.Host.udpReading (l ++ [] ++ [ev])
              (h ++ [.down (.unit hdh.requested out'.val)]) :=
            kept_step hrun1 hk1 (RunSteps.cons hfact hstep .nil)
              (by simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, hbe, tookBelow])
              (by simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, hae, tookAbove])
              (by simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, hue, ups]; exact .nil)
              (by
                simp only [downs, List.flatMap_cons, List.flatMap_nil, List.append_nil]
                exact hde.imp (fun x y hxy => (udpReading_down_iff x y).2 hxy))
          have hsim2' : Sim mem c s2 q2
              (ups (h ++ [.down (.unit hdh.requested out'.val)])) n := by
            rw [ups_append, show ups [.down (.unit hdh.requested out'.val)] = [] from rfl,
              List.append_nil]
            exact hsim2
          refine ⟨s2, out', [ev], hemit, hout',
            ⟨q2, { run := hrun2, kept := hk2, sim := hsim2' }⟩,
            (fun _ _ _ ht => nomatch ht),
            (fun _ => recoverable_udp hRows' facts hf_send hrun2 hsim2' _)⟩
        · -- unsent
          intro f
          obtain ⟨s2, hres⟩ :=
            unsent_sim mem hRows' hsim1 hready now f facts hf_send
          have hunsent := hres.returns
          obtain ⟨es', q2, hev⟩ := hres.after
          have hsteps' := hev.steps
          have hbu := hev.below
          have hau := hev.above
          have huu := hev.up
          have hdu := hev.down
          have hsim2 := hev.sim
          have hrun2 := runs_of_runSteps hrun1 hsteps'
          have hk2 : Kept (Udp.Host.form Msg facts) Udp.Host.udpReading (l ++ [] ++ es')
              (h ++ [.down (.request hdh.requested), .unsent f]) :=
            kept_step hrun1 hk1 hsteps'
              (by simp only [hbu, tookBelow, udpReading_below_eq, List.nil_append, List.append_nil])
              (by simp only [hau, tookAbove, List.nil_append, List.append_nil])
              (by simp only [huu, ups]; exact .nil)
              (by
                simp only [downs]
                exact hdu.imp (fun x y hxy => (udpReading_down_iff x y).2 hxy))
          have hsim2' : Sim mem c s2 q2
              (ups (h ++ [.down (.request hdh.requested), .unsent f])) n := by
            rw [ups_append, show ups [.down (.request hdh.requested), .unsent f] = [] from rfl,
              List.append_nil]
            exact hsim2
          refine ⟨s2, es', hunsent,
            ⟨q2, { run := hrun2, kept := hk2, sim := hsim2' }⟩,
            (fun _ _ _ ht => nomatch ht),
            (fun _ => recoverable_udp hRows' facts hf_send hrun2 hsim2' _)⟩
        · -- deferred: marks the chosen row deferred at `now`, preserving `Sim`
          obtain ⟨s2, hdef, hsim2, -⟩ :=
            deferred_sim mem hRows' hsim1 now
          have hrun2 : Rfc.Runs (fun q : Udp.Host.Run => facts.Coherent ∧ q = { host := { ports := [] } })
              (fun q e q' => e.Factual facts q ∧ Udp.Host.RunStep (Message := Msg) q e q')
              (l ++ [] ++ []) q := by
            simp only [List.append_nil]; exact hrun
          have hk2 : Kept (Udp.Host.form Msg facts) Udp.Host.udpReading (l ++ [] ++ []) h := by
            simp only [List.append_nil]; exact hk
          exact ⟨s2, [], hdef, ⟨q, { run := hrun2, kept := hk2, sim := hsim2 }⟩,
            (fun _ _ _ ht => nomatch ht),
            (fun _ => recoverable_udp hRows' facts hf_send hrun2 hsim2 _)⟩
      · -- o = none, pull = Nothing, wake = U64.max ⇒ Finished
        obtain ⟨s'', hpullN⟩ := hpullN
        obtain ⟨-, herrs, -⟩ := hnone ho s'' hpullN
        obtain ⟨w', hwo⟩ := wake_sim mem hRows' hsim1
        have hw' := hwo.call
        have hiff := hwo.idle
        have hw0 :
            Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.wake
              { mem with } s1 = ok w := hwake
        rw [hw0, Result.ok.injEq] at hw'
        subst hw'
        have hw_eq : w = core.num.U64.MAX :=
          UScalar.eq_of_val_eq (by rw [hwmax]; simp [core.num.U64.MAX, U64.max_eq, U64.rMax])
        exact ⟨q, hrun1, hiff.2 hw_eq, herrs⟩
    · -- wake
      intro s l h ⟨q, { run := hrun, sim := hsim, .. }⟩
      obtain ⟨w, hw⟩ := wake_sim mem hRows' hsim
      exact ⟨w, hw.call, fun _ t hnot => absurd (recoverable_udp hRows' facts hf_send hrun hsim t) hnot⟩
    · -- progress
      classical
      have hburst_eq : ∀ {s q ups}, Sim mem c s q ups n →
          UdpLayerNoHangs.burst mem n s = q.sending.length :=
        fun hs => UdpLayerNoHangs.burst_eq mem hRows' hs
      refine ⟨fun _ => 0, UdpLayerNoHangs.burst mem n, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · -- pull = .Taken is impossible for UDP
        intro s l h now s' ⟨q, { sim := hsim, .. }⟩ hpull
        obtain ⟨p, _, hres⟩ :=
          pull_sim mem hM' hRows' hsim now facts hf_send
        have hpull' := hres.returns
        obtain ⟨_, _, hev⟩ := hres.after
        have hne := hev.not_taken
        rw [hpull] at hpull'
        simp only [Result.ok.injEq, Prod.mk.injEq] at hpull'
        exact absurd hpull'.1.symm hne
      · intro _ _ _ _ _ _ _; exact Nat.le_refl 0
      · intro _ _ _ _ _ _ _; exact Nat.le_refl 0
      · -- prepare = none ∧ pull = Nothing ∧ wake ≠ U64.max ⇒ deferred rows unblock at w = U64.max - 1
        intro s l h now s' s'' w ⟨q, { sim := hsim, .. }⟩ hprep hpull hwake hne hclk
        obtain ⟨o, s1, hres⟩ :=
          prepare_sim mem hM' hRows' hsim now
        have hprep' := hres.prepare
        have hsim1 := hres.sim
        have hnone := hres.idle
        have hprep0 :
            Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare
              { mem with } s now = ok (none, s') := hprep
        rw [hprep0] at hprep'
        simp only [Result.ok.injEq, Prod.mk.injEq] at hprep'
        obtain ⟨rfl, rfl⟩ := hprep'
        obtain ⟨hse', -, hall⟩ := hnone rfl s'' hpull
        obtain ⟨w', hwo⟩ := wake_sim mem hRows' hsim1
        have hwake' := hwo.call
        have hiff := hwo.idle
        have hdefw := hwo.deferred
        have hwake0 :
            Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.wake
              { mem with } s' = ok w := hwake
        rw [hwake0] at hwake'
        simp only [Result.ok.injEq] at hwake'
        subst hwake'
        have hwne : w ≠ core.num.U64.MAX := fun e => by
          apply hne; rw [e]; simp [core.num.U64.MAX, U64.max_eq, U64.rMax]
        have hwd :=
          hdefw (fun i sock hi hsi => (hall i sock hi hsi).imp id (fun h => ⟨h.2.1, h.2.2⟩)) hwne
        have hwval := hwd.at_deferral
        have hsdef_ne := hwd.deferred
        obtain ⟨i0, sock0, hbusy⟩ := hwd.busy
        have hi0 := hbusy.lt
        have hsi0 := hbusy.row
        have htx0 := hbusy.nonempty
        have hdef_eq_now : s'.deferred_at = now := by
          rcases hall i0 sock0 hi0 hsi0 with h0 | ⟨heq, -, -⟩
          · exact absurd h0 htx0
          · exact heq
        have hlatest0 : ∀ xs : List (Udp.Host.Ev Msg), (Udp.Host.form Msg facts).latest xs = 0 := by
          intro xs
          induction xs with
          | nil => rfl
          | cons _ _ ih => exact ih
        have hclk_eq : (Udp.Host.form Msg facts).clock l now = now.val := by
          have h0 := hclk
          unfold Machines.Rfc.clock Machines.callTime at h0 ⊢
          rw [hlatest0 l] at h0 ⊢
          have hm : 2 ≤ U64.max := by simp [U64.max_eq, U64.rMax]
          omega
        have hnow_lt : now.val < w.val := by
          rw [hclk_eq] at hclk
          have hm : 2 ≤ U64.max := by simp [U64.max_eq, U64.rMax]
          omega
        have hw_ne_def : w ≠ s'.deferred_at := by
          rw [hdef_eq_now]
          intro e; rw [e] at hnow_lt; omega
        refine ⟨by rw [hclk_eq]; exact hnow_lt, ?_⟩
        obtain ⟨o'', s3, hres⟩ :=
          prepare_sim mem hM' hRows' hsim1 w
        have hprep3 := hres.prepare
        have hsim3 := hres.sim
        have hclr3 := hres.clears_deferral
        have hnone3 := hres.idle
        have hs3_def : s3.deferred_at = core.num.U64.MAX := hclr3 hse' hsdef_ne hw_ne_def
        refine ⟨o'', s3, hprep3, ?_⟩
        cases o'' with
        | some hd'' => exact Or.inl rfl
        | none =>
          obtain ⟨p3, s4, hres⟩ :=
            pull_sim mem hM' hRows' hsim3 w facts hf_send
          have hpull3 := hres.returns
          obtain ⟨_, _, hev⟩ := hres.after
          have hpne3 := hev.not_taken
          cases p3 with
          | Up x => exact Or.inr (Or.inl ⟨x, s4, hpull3⟩)
          | Taken => exact absurd rfl hpne3
          | Nothing =>
            exfalso
            obtain ⟨-, -, hall3⟩ := hnone3 rfl s4 hpull3
            have hall3_0 : ∀ i sock, i.val < n.val → mem.fictionet_corelayerRowsSelf_RowsSocketInst.row s3.rows i = ok (some sock) →
                sock.tx.len = 0#usize := fun i sock hi hsi => by
              rcases hall3 i sock hi hsi with h0 | ⟨-, hne_max, -⟩
              · exact h0
              · exact absurd hs3_def hne_max
            obtain ⟨w3, hwo3⟩ := wake_sim mem hRows' hsim3
            have hiff3 := hwo3.idle
            have hqnil : q.sending = [] := by
              obtain ⟨g, hg, hgn, hperm⟩ := hsim3.rows
              have hflat : (List.range n.val).flatMap g = [] := by
                rw [List.flatMap_eq_nil_iff]
                intro j hj
                rw [List.mem_range] at hj
                have hjb : j < 2 ^ UScalarTy.Usize.numBits := by have := n.hBounds; scalar_tac
                let ji : Usize := UScalar.ofNatCore j hjb
                have hjv : ji.val = j := UScalar.ofNatCore_val_eq hjb
                obtain ⟨o, _, hrowAt⟩ := hRows'.law.agree s3.rows ji
                have ho := hrowAt.row
                rcases o with _ | sock
                · have := (hgn ji (by omega) ho).1; rwa [hjv] at this
                · have htx0' := hall3_0 ji sock (by omega) ho
                  obtain ⟨es, met, pay, htq⟩ := (hg ji sock (by omega) ho).tx
                  have hv := htq.view
                  have hfa := htq.sends
                  have hes0 : es = [] := List.eq_nil_of_length_eq_zero
                    (by have := hv.len; rw [htx0'] at this; simpa using this.symm)
                  subst hes0
                  rw [List.forall₂_nil_left_iff] at hfa
                  rwa [hjv] at hfa
              rw [hflat] at hperm
              exact List.perm_nil.1 hperm.symm
            exact hwne (hiff.1 hqnil)
      · -- emit strictly decreases burst
        intro s l h now hd s' out s'' out' ⟨q, { sim := hsim, .. }⟩ hprep hout hemit
        obtain ⟨o, s1, hres⟩ :=
          prepare_sim mem hM' hRows' hsim now
        have hprep' := hres.prepare
        have hsim1 := hres.sim
        have hsome := hres.ready
        have hprep0 :
            Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare
              { mem with } s now = ok (some hd, s') := hprep
        rw [hprep0] at hprep'
        simp only [Result.ok.injEq, Prod.mk.injEq] at hprep'
        obtain ⟨rfl, rfl⟩ := hprep'
        obtain ⟨-, hready⟩ := hsome hd rfl
        obtain ⟨s2, out2, hres⟩ :=
          emit_sim mem hRows' hsim1 hready now out hout facts hf_send
        have hemit' := hres.returns
        obtain ⟨_, q2, hev⟩ := hres.after
        have hsim2 := hev.sim
        have hlt := hev.shrinks
        have hemit0 :
            Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.emit
              { mem with } s' now out = ok (s'', out') := hemit
        rw [hemit0] at hemit'
        simp only [Result.ok.injEq, Prod.mk.injEq] at hemit'
        obtain ⟨rfl, -⟩ := hemit'
        rw [hburst_eq hsim2, hburst_eq hsim]
        exact hlt
      · -- unsent strictly decreases burst
        intro s l h now hd s' f s'' ⟨q, { sim := hsim, .. }⟩ hprep hunsent
        obtain ⟨o, s1, hres⟩ :=
          prepare_sim mem hM' hRows' hsim now
        have hprep' := hres.prepare
        have hsim1 := hres.sim
        have hsome := hres.ready
        have hprep0 :
            Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare
              { mem with } s now = ok (some hd, s') := hprep
        rw [hprep0] at hprep'
        simp only [Result.ok.injEq, Prod.mk.injEq] at hprep'
        obtain ⟨rfl, rfl⟩ := hprep'
        obtain ⟨-, hready⟩ := hsome hd rfl
        obtain ⟨s2, hres⟩ :=
          unsent_sim mem hRows' hsim1 hready now f facts hf_send
        have hunsent' := hres.returns
        obtain ⟨_, q2, hev⟩ := hres.after
        have hsim2 := hev.sim
        have hlt := hev.shrinks
        have hunsent0 :
            Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.unsent
              { mem with } s' now f = ok s'' := hunsent
        rw [hunsent0] at hunsent'
        simp only [Result.ok.injEq] at hunsent'
        subst hunsent'
        rw [hburst_eq hsim2, hburst_eq hsim]
        exact hlt

#print axioms udp_meets_rfc_with_relation

/-- `udp_meets_rfc` with what its relation says of a related state: the
layer's configuration `c`, the rows' count `n` and the RFC spec's `facts`
(their send facts `c`'s, `c`'s slot count the arena's), and each related state
simulating a run state of `rfc/udp` (`Sim`). `udp_no_hangs` reads it. -/
theorem udp_meets_rfc_sim
    (hM : Machines.Storage.SliceLawful mem.coreconvertAsRefSelf_MetaSliceMetaInst
      mem.coreconvertAsMutSelf_MetaSliceMetaInst)
    (hP : Machines.Storage.SliceLawful mem.coreconvertAsRefSelf_PayloadSliceU8Inst
      mem.coreconvertAsMutSelf_PayloadSliceU8Inst)
    (hRows : Machines.Storage.RowsLawful mem.fictionet_corelayerRowsSelf_RowsSocketInst)
    (config : memory.Config) (host : memory.HostConfig) (arenas : memory.Arenas X M P R AD)
    (s₀ : Udp X M P R AD)
    (start : Udp.new mem config host arenas = ok (some s₀)) :
    let v4 := Udp.Host.readOr ((fun a => a.val) <$> mem.AddressListInst.ipv4 arenas.addresses) []
    let v6 := Udp.Host.readOr ((fun a => a.val) <$> mem.AddressListInst.ipv6 arenas.addresses) []
    let s4 := Udp.Host.readOr (source4_of mem.AddressListInst host.source4 arenas.addresses) host.source4
    ∃ Rel,
      Rel s₀ [] [] ∧
      MeetsRfc
        (Udp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8FromUdpUsizeSharedASliceU8IcmpMessagePortUnreachableDatagramSharedASliceU8RecvErrorNoUnitIpSendU32TupleSendRefusalTuple
          mem)
        ({ call := fun s now qy => do
             let (x, s', out') ← Udp.call mem s now qy.1 qy.2
             ok ((x, out'), s')
           admits := fun _ _ => True } :
          Api (Udp X M P R AD)
            (fictionet_interface_datagrams_with_ports.ToUdp Usize (Slice U8) × Slice U8)
            (Option (fictionet_interface_datagrams_with_ports.FromUdp Usize Usize
              fictionet_interface_datagrams.IcmpMessage) × Slice U8))
        (Udp.Host.form fictionet_interface_datagrams.IcmpMessage
          (Udp.Host.udpLayerFacts s4 host.source6 v4 v6 host.size4_max host.size6_max
            config.payload_bytes host.ephemeral_key
            (Udp.Host.udpSlotCount mem.fictionet_corelayerRowsSelf_RowsSocketInst arenas.rows)
            ephemeral_draw))
        Udp.Host.udpReading
        Udp.maxLength
        Udp.Host.udpBack
        (fun _ _ => True)
        Rel (arrivalEvidence := some Udp.Host.udpArrivalEvidence) ∧
      ∃ (c : Cfg) (n : Usize) (facts : Udp.Host.Facts),
        facts.sendFacts = sendFactsOf c ∧
        c.slotCount = Udp.Host.udpSlotCount mem.fictionet_corelayerRowsSelf_RowsSocketInst arenas.rows ∧
        ∀ s l h, Rel s l h → ∃ q ups, Sim mem c s q ups n := by
  intro v4 v6 s4
  obtain ⟨c,n,facts,e,send,slots,start',meets⟩ :=
    udp_meets_rfc_with_relation mem hM hP hRows config host arenas s₀ start
  subst facts
  exact ⟨_, start', meets, c, n, _, send, slots, fun _ _ _ ⟨q,r⟩ => ⟨q,_,r.sim⟩⟩

/-- The translated UDP layer (`FictionetLayerUdp`) meets `rfc/udp`
(`Udp.Host.form`) in the call form (`Machines.Calls.MeetsRfc`) from any state
built by `Udp.new`, for every lawful storage instance. The RFC spec's facts
read the host's other addresses from the configured arena, as `Udp::new` reads
them through `AddressList`: the IPv4 and IPv6 lists of any length (`v4`,
`v6`), and the interface's IPv4 source as `Udp::new` takes it (`s4`,
`source4_of`): the configured one, or while that is 0 the first held IPv4
address. See `udp_meets_rfc_sim` for the proof. -/
theorem udp_meets_rfc
    (hM : Machines.Storage.SliceLawful mem.coreconvertAsRefSelf_MetaSliceMetaInst
      mem.coreconvertAsMutSelf_MetaSliceMetaInst)
    (hP : Machines.Storage.SliceLawful mem.coreconvertAsRefSelf_PayloadSliceU8Inst
      mem.coreconvertAsMutSelf_PayloadSliceU8Inst)
    (hRows : Machines.Storage.RowsLawful mem.fictionet_corelayerRowsSelf_RowsSocketInst)
    (config : memory.Config) (host : memory.HostConfig) (arenas : memory.Arenas X M P R AD)
    (s₀ : Udp X M P R AD)
    (start : Udp.new mem config host arenas = ok (some s₀)) :
    let v4 := Udp.Host.readOr ((fun a => a.val) <$> mem.AddressListInst.ipv4 arenas.addresses) []
    let v6 := Udp.Host.readOr ((fun a => a.val) <$> mem.AddressListInst.ipv6 arenas.addresses) []
    let s4 := Udp.Host.readOr (source4_of mem.AddressListInst host.source4 arenas.addresses) host.source4
    ∃ Rel,
      Rel s₀ [] [] ∧
      MeetsRfc
        (Udp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8FromUdpUsizeSharedASliceU8IcmpMessagePortUnreachableDatagramSharedASliceU8RecvErrorNoUnitIpSendU32TupleSendRefusalTuple
          mem)
        ({ call := fun s now qy => do
             let (x, s', out') ← Udp.call mem s now qy.1 qy.2
             ok ((x, out'), s')
           admits := fun _ _ => True } :
          Api (Udp X M P R AD)
            (fictionet_interface_datagrams_with_ports.ToUdp Usize (Slice U8) × Slice U8)
            (Option (fictionet_interface_datagrams_with_ports.FromUdp Usize Usize
              fictionet_interface_datagrams.IcmpMessage) × Slice U8))
        (Udp.Host.form fictionet_interface_datagrams.IcmpMessage
          (Udp.Host.udpLayerFacts s4 host.source6 v4 v6 host.size4_max host.size6_max
            config.payload_bytes host.ephemeral_key
            (Udp.Host.udpSlotCount mem.fictionet_corelayerRowsSelf_RowsSocketInst arenas.rows)
            ephemeral_draw))
        Udp.Host.udpReading
        Udp.maxLength
        Udp.Host.udpBack
        (fun _ _ => True)
        Rel (arrivalEvidence := some Udp.Host.udpArrivalEvidence) := by
  intro v4 v6 s4
  obtain ⟨Rel, h0, hm, -⟩ := udp_meets_rfc_sim mem hM hP hRows config host arenas s₀ start
  exact ⟨Rel, h0, hm⟩

#print axioms udp_meets_rfc_sim
#print axioms udp_meets_rfc

end UdpLayerTop
