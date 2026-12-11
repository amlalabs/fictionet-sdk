import FictionetStack.Groups.tx_Stack_prepare_ip_loop
import CoreProofs.Lemmas.Loop.Admissible
import Library

open Aeneas Aeneas.Std Result ControlFlow Error
open fictionet_stack

set_option autoImplicit false

namespace StackEffect.Tx

variable {R MB : Usize}

theorem prepare_ip_loop_eq
  (now : Std.U64)
  (link : fictionet_layer_link.Link fictionet_layer_link.memory.Arrays (Array
  Std.U32 4#usize) (Array fictionet_layer_link.Neighbour 8#usize) (Array
  fictionet_layer_link.nd.Own 4#usize) (Array
  fictionet_layer_link.nd.Neighbour6 8#usize) (Array
  fictionet_layer_link.nd.Router6 2#usize) (Array fictionet_layer_link.nd.Dest6
  8#usize) (Array fictionet_layer_link.Owed 8#usize) (Array
  fictionet_layer_link.OwedUp 32#usize))
  (ip : fictionet_layer_ip.Ip (IpArena R MB) (Array fictionet_layer_ip.Cidr4 4#usize)
  (Array fictionet_layer_ip.Cidr6 4#usize) (Array
  fictionet_layer_ip.routes.Route4 8#usize) (Array
  fictionet_layer_ip.routes.Route6 8#usize) (Array
  fictionet_layer_ip.reasm.Slot 4#usize) (Array Std.U8 R) (Array
  fictionet_layer_ip.icmp.Message 2#usize) (Array Std.U8 MB) (Array
  fictionet_layer_ip.PathMtu4 61#usize) (Array fictionet_layer_ip.Pmtu6
  61#usize)) (result : Option tx.IpStep) (done1 : Bool) :
    tx.Stack.prepare_ip_loop now link ip result done1 = (do
  if done1
  then ok (link, ip, result)
  else
    let (o, ip1) ←
      fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.prepare
        (IpArena.Insts.Fictionet_layer_ipMemoryMemoryArrayCidr44ArrayCidr64ArrayRoute48ArrayRoute68ArraySlot4ArrayU8RArrayMessage2ArrayU8MBArrayPathMtu461ArrayPmtu661 R MB)
        ip now
    match o with
    | none => tx.Stack.prepare_ip_loop now link ip1 result true
    | some unit =>
      let s ←
        fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.header
          fictionet_layer_link.memory.Arrays.Insts.Fictionet_layer_linkMemoryMemoryArrayU324ArrayNeighbour8ArrayOwn4ArrayNeighbour68ArrayRouter62ArrayDest68ArrayOwed8ArrayOwedUp32
          link unit.requested
      match s with
      | fictionet_core.layer.Sending.Now link_hdr =>
        let total ← link_hdr.len + unit.len
        if total < link_hdr.least
        then
          tx.Stack.prepare_ip_loop now link ip1 (some (tx.IpStep.Emit
            {
              link_len := link_hdr.len,
              total,
              frame_len := link_hdr.least,
              request := unit.requested
            })) true
        else
          tx.Stack.prepare_ip_loop now link ip1 (some (tx.IpStep.Emit
            {
              link_len := link_hdr.len,
              total,
              frame_len := total,
              request := unit.requested
            })) true
      | fictionet_core.layer.Sending.Later =>
        let link1 ←
          fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.want
            fictionet_layer_link.memory.Arrays.Insts.Fictionet_layer_linkMemoryMemoryArrayU324ArrayNeighbour8ArrayOwn4ArrayNeighbour68ArrayRouter62ArrayDest68ArrayOwed8ArrayOwedUp32
            link now unit.requested
        tx.Stack.prepare_ip_loop now link1 ip1 (some tx.IpStep.DrainLink) true
      | fictionet_core.layer.Sending.Never why =>
        let ip2 ←
          fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.unsent
            (IpArena.Insts.Fictionet_layer_ipMemoryMemoryArrayCidr44ArrayCidr64ArrayRoute48ArrayRoute68ArraySlot4ArrayU8RArrayMessage2ArrayU8MBArrayPathMtu461ArrayPmtu661 R MB)
            ip1 now why
        tx.Stack.prepare_ip_loop now link ip2 result done1
  ) := by
  exact tx.Stack.prepare_ip_loop.eq_def now link ip result done1

/-- The link as `prepare_ip`'s loop holds it. -/
abbrev PrepLink :=
  fictionet_layer_link.Link fictionet_layer_link.memory.Arrays (Array Std.U32 4#usize)
    (Array fictionet_layer_link.Neighbour 8#usize) (Array fictionet_layer_link.nd.Own 4#usize)
    (Array fictionet_layer_link.nd.Neighbour6 8#usize) (Array fictionet_layer_link.nd.Router6 2#usize)
    (Array fictionet_layer_link.nd.Dest6 8#usize) (Array fictionet_layer_link.Owed 8#usize)
    (Array fictionet_layer_link.OwedUp 32#usize)

/-- IP as `prepare_ip`'s loop holds it. -/
abbrev PrepIp (R MB : Usize) :=
  fictionet_layer_ip.Ip (IpArena R MB) (Array fictionet_layer_ip.Cidr4 4#usize)
    (Array fictionet_layer_ip.Cidr6 4#usize) (Array fictionet_layer_ip.routes.Route4 8#usize)
    (Array fictionet_layer_ip.routes.Route6 8#usize) (Array fictionet_layer_ip.reasm.Slot 4#usize)
    (Array Std.U8 R) (Array fictionet_layer_ip.icmp.Message 2#usize)
    (Array Std.U8 MB) (Array fictionet_layer_ip.PathMtu4 61#usize)
    (Array fictionet_layer_ip.Pmtu6 61#usize)

/-- The plan `prepare_ip` answers for IP's unit `u` under the link header
`hd`, `total` octets in all. -/
def ipPlan (hd : fictionet_core.layer.Header fictionet_interface_frames.Device)
    (u : fictionet_core.layer.Header (fictionet_interface_packets.Frame Std.U32)) (total : Std.Usize) :
    tx.IpOnlyPlan :=
  { link_len := hd.len, total, frame_len := if total < hd.least then hd.least else total,
    request := u.requested }

/-- **A run of `prepare_ip`'s loop** at `now`, from the link `l`, IP `i` and
the answer so far `res`, to what it answers: IP owes nothing; IP's unit
gets the link's header now and is planned; the link answers `Later` and is
asked for its next hop; or the link can never send it, IP drops it, and
the loop goes on. -/
inductive PrepareIpRun (now : Std.U64) :
    PrepLink → (PrepIp R MB) → Option tx.IpStep → PrepLink × (PrepIp R MB) × Option tx.IpStep → Prop
  /-- IP owes nothing. -/
  | quiet {l : PrepLink} {i i₁ : (PrepIp R MB)} {res : Option tx.IpStep}
      (prepare : fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.prepare
        (IpArena.Insts.Fictionet_layer_ipMemoryMemoryArrayCidr44ArrayCidr64ArrayRoute48ArrayRoute68ArraySlot4ArrayU8RArrayMessage2ArrayU8MBArrayPathMtu461ArrayPmtu661 R MB) i now = ok (none, i₁)) :
      PrepareIpRun now l i res (l, i₁, res)
  /-- IP's unit, the link's header now. -/
  | emit {l : PrepLink} {i i₁ : (PrepIp R MB)} {res : Option tx.IpStep}
      {u : fictionet_core.layer.Header (fictionet_interface_packets.Frame Std.U32)}
      {hd : fictionet_core.layer.Header fictionet_interface_frames.Device} {total : Std.Usize}
      (prepare : fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.prepare
        (IpArena.Insts.Fictionet_layer_ipMemoryMemoryArrayCidr44ArrayCidr64ArrayRoute48ArrayRoute68ArraySlot4ArrayU8RArrayMessage2ArrayU8MBArrayPathMtu461ArrayPmtu661 R MB) i now = ok (some u, i₁))
      (header : fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.header
        fictionet_layer_link.memory.Arrays.Insts.Fictionet_layer_linkMemoryMemoryArrayU324ArrayNeighbour8ArrayOwn4ArrayNeighbour68ArrayRouter62ArrayDest68ArrayOwed8ArrayOwedUp32 l u.requested = ok (.Now hd))
      (add : hd.len + u.len = ok total) :
      PrepareIpRun now l i res (l, i₁, some (.Emit (ipPlan hd u total)))
  /-- IP's unit waits on the link's next hop. -/
  | later {l l₁ : PrepLink} {i i₁ : (PrepIp R MB)} {res : Option tx.IpStep}
      {u : fictionet_core.layer.Header (fictionet_interface_packets.Frame Std.U32)}
      (prepare : fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.prepare
        (IpArena.Insts.Fictionet_layer_ipMemoryMemoryArrayCidr44ArrayCidr64ArrayRoute48ArrayRoute68ArraySlot4ArrayU8RArrayMessage2ArrayU8MBArrayPathMtu461ArrayPmtu661 R MB) i now = ok (some u, i₁))
      (header : fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.header
        fictionet_layer_link.memory.Arrays.Insts.Fictionet_layer_linkMemoryMemoryArrayU324ArrayNeighbour8ArrayOwn4ArrayNeighbour68ArrayRouter62ArrayDest68ArrayOwed8ArrayOwedUp32 l u.requested = ok .Later)
      (want : fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.want
        fictionet_layer_link.memory.Arrays.Insts.Fictionet_layer_linkMemoryMemoryArrayU324ArrayNeighbour8ArrayOwn4ArrayNeighbour68ArrayRouter62ArrayDest68ArrayOwed8ArrayOwedUp32 l now u.requested = ok l₁) :
      PrepareIpRun now l i res (l₁, i₁, some .DrainLink)
  /-- The link can never send IP's unit: IP drops it and the loop goes on. -/
  | never {l : PrepLink} {i i₁ i₂ : (PrepIp R MB)} {res : Option tx.IpStep}
      {u : fictionet_core.layer.Header (fictionet_interface_packets.Frame Std.U32)}
      {why : fictionet_interface_datagrams.SendRefusal} {r : PrepLink × (PrepIp R MB) × Option tx.IpStep}
      (prepare : fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.prepare
        (IpArena.Insts.Fictionet_layer_ipMemoryMemoryArrayCidr44ArrayCidr64ArrayRoute48ArrayRoute68ArraySlot4ArrayU8RArrayMessage2ArrayU8MBArrayPathMtu461ArrayPmtu661 R MB) i now = ok (some u, i₁))
      (header : fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.header
        fictionet_layer_link.memory.Arrays.Insts.Fictionet_layer_linkMemoryMemoryArrayU324ArrayNeighbour8ArrayOwn4ArrayNeighbour68ArrayRouter62ArrayDest68ArrayOwed8ArrayOwedUp32 l u.requested = ok (.Never why))
      (unsent : fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.unsent
        (IpArena.Insts.Fictionet_layer_ipMemoryMemoryArrayCidr44ArrayCidr64ArrayRoute48ArrayRoute68ArraySlot4ArrayU8RArrayMessage2ArrayU8MBArrayPathMtu461ArrayPmtu661 R MB) i₁ now why = ok i₂)
      (rest : PrepareIpRun now l i₂ res r) :
      PrepareIpRun now l i res r

private theorem prepare_ip_loop_done (now : Std.U64) (l : PrepLink) (i : (PrepIp R MB)) (res : Option tx.IpStep) :
    tx.Stack.prepare_ip_loop now l i res true = ok (l, i, res) := by
  rw [prepare_ip_loop_eq]
  rfl

/-- **The loop's run, both ways.** -/
theorem prepare_ip_loop_iff (now : Std.U64) (l : PrepLink) (i : (PrepIp R MB)) (res : Option tx.IpStep)
    (r : PrepLink × (PrepIp R MB) × Option tx.IpStep) :
    tx.Stack.prepare_ip_loop now l i res false = ok r ↔ PrepareIpRun now l i res r := by
  constructor
  · suffices key : ∀ (l : PrepLink) (i : (PrepIp R MB)) (res : Option tx.IpStep) (done : Bool)
        (r : PrepLink × (PrepIp R MB) × Option tx.IpStep), tx.Stack.prepare_ip_loop now l i res done = ok r →
        (done = true → r = (l, i, res)) ∧ (done = false → PrepareIpRun now l i res r) from
      fun h => (key l i res false r h).2 rfl
    apply tx.Stack.prepare_ip_loop.fixpoint_induct
      (motive := fun f => ∀ (l : PrepLink) (i : (PrepIp R MB)) (res : Option tx.IpStep)
        (done : Bool) (r : PrepLink × (PrepIp R MB) × Option tx.IpStep), f l i res done = ok r →
        (done = true → r = (l, i, res)) ∧ (done = false → PrepareIpRun now l i res r))
    · exact Loop.answers_admissible4 (fun (l : PrepLink) (i : (PrepIp R MB))
        (res : Option tx.IpStep) (done : Bool) (r : PrepLink × (PrepIp R MB) × Option tx.IpStep) =>
        (done = true → r = (l, i, res)) ∧ (done = false → PrepareIpRun now l i res r))
    · intro f ih l i res done r h
      dsimp only at h
      cases done with
      | true =>
        simp only [↓reduceIte] at h
        exact ⟨fun _ => (Library.ok_inj h).symm, fun e => Bool.noConfusion e⟩
      | false =>
        refine ⟨fun e => Bool.noConfusion e, fun _ => ?_⟩
        simp only [Bool.false_eq_true, ↓reduceIte] at h
        obtain ⟨⟨o, i1⟩, hprep, h⟩ := Library.bind_ok_inv h
        cases o with
        | none =>
          have e := (ih l i1 res true r h).1 rfl
          subst e
          exact .quiet hprep
        | some u =>
          obtain ⟨sd, hhead, h⟩ := Library.bind_ok_inv h
          cases sd with
          | Now hd =>
            simp only at h
            obtain ⟨total, hadd, h⟩ := Library.bind_ok_inv h
            have run := PrepareIpRun.emit (res := res) hprep hhead hadd
            by_cases hlt : total < hd.least
            · simp only [hlt, ↓reduceIte] at h
              have e := (ih l i1 _ true r h).1 rfl
              subst e
              simpa [ipPlan, hlt] using run
            · simp only [hlt, ↓reduceIte] at h
              have e := (ih l i1 _ true r h).1 rfl
              subst e
              simpa [ipPlan, hlt] using run
          | Later =>
            simp only at h
            obtain ⟨l1, hwant, h⟩ := Library.bind_ok_inv h
            have e := (ih l1 i1 _ true r h).1 rfl
            subst e
            exact .later hprep hhead hwant
          | Never why =>
            simp only at h
            obtain ⟨i2, hunsent, h⟩ := Library.bind_ok_inv h
            exact .never hprep hhead hunsent ((ih l i2 res false r h).2 rfl)
  · intro run
    induction run with
    | @quiet i i₁ res prepare =>
      rw [prepare_ip_loop_eq]
      simp [prepare, prepare_ip_loop_done]
    | @emit i i₁ res u hd total prepare header add =>
      rw [prepare_ip_loop_eq]
      by_cases hlt : total < hd.least
      · simp [prepare, header, add, hlt, ipPlan, prepare_ip_loop_done]
        intro h
        have : total.val < hd.least.val := hlt
        omega
      · simp [prepare, header, add, hlt, ipPlan, prepare_ip_loop_done]
        intro h
        exact absurd h hlt
    | @later l₁ i i₁ res u prepare header want =>
      rw [prepare_ip_loop_eq]
      simp [prepare, header, want, prepare_ip_loop_done]
    | @never i i₁ i₂ res u why r prepare header unsent rest ih =>
      rw [prepare_ip_loop_eq]
      simpa [prepare, header, unsent] using ih

end StackEffect.Tx
