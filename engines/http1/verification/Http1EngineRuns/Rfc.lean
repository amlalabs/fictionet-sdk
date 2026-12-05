import Http1Engine.Lemmas.Runs.ServerSteps
import Http1Engine.Step.Runs.ClientSteps
import Http1Engine.Lemmas.LengthBody.Entry
import Http1Engine.Lemmas.LengthBody.Run

/-! # End-to-end RFC 9112 connection trace theorems for the HTTP/1.1 engine

`http1_server_meets_rfc` and `http1_client_meets_rfc` lift the step invariants of
`Http1EngineRuns.ServerSteps` and `Http1EngineRuns.ClientSteps` to every run of the
translated `Http1` engine over the byte-stream and command interfaces (`codec::SM` and
`Source`), without crossing layers. -/

open Aeneas Aeneas.Std Result fictionet_engine_http1

namespace Http1EngineRuns

private theorem lift_sendRequest {H : Type} (hH : fields.Head H) {head : H}
    {method : fictionet_codec.parse.Span} {l₁ l₂ : List Http1Spec.ClientEvent}
    (hsub : ∀ e, e ∈ l₁ → e ∈ l₂)
    (h : ∃ oc meth c, hH.octets head = ok oc ∧
      fields.part oc method.start method.end = ok meth ∧
      Http1Spec.ClientEvent.sendRequest (meth.val.map fun b => UInt8.ofNat b.val) c ∈ l₁) :
    ∃ oc meth c, hH.octets head = ok oc ∧
      fields.part oc method.start method.end = ok meth ∧
      Http1Spec.ClientEvent.sendRequest (meth.val.map fun b => UInt8.ofNat b.val) c ∈ l₂ :=
  h.imp fun _ hm => hm.imp fun _ hc => hc.imp fun _ hp => ⟨hp.1, hp.2.1, hsub _ hp.2.2⟩

private theorem lift_recvRequest {l₁ l₂ : List Http1Spec.ServerEvent} {num : U64}
    (hsub : ∀ e, e ∈ l₁ → e ∈ l₂)
    (h : ∃ k m v fs, Http1Spec.ServerEvent.recvRequest k m v fs ∈ l₁ ∧ k % 2 ^ 64 = num.val) :
    ∃ k m v fs, Http1Spec.ServerEvent.recvRequest k m v fs ∈ l₂ ∧ k % 2 ^ 64 = num.val :=
  h.imp fun _ hm => hm.imp fun _ hv => hv.imp fun _ hfs => hfs.imp fun _ hp => ⟨hsub _ hp.1, hp.2⟩

private theorem lift_recvResponse {l₁ l₂ : List Http1Spec.ClientEvent} {st_c : U16}
    (hsub : ∀ e, e ∈ l₁ → e ∈ l₂)
    (h : ∃ m v fs t, Http1Spec.ClientEvent.recvResponse m st_c.val v fs t ∈ l₁ ∧
      Http1Spec.isInformational st_c.val = false) :
    ∃ m v fs t, Http1Spec.ClientEvent.recvResponse m st_c.val v fs t ∈ l₂ ∧
      Http1Spec.isInformational st_c.val = false :=
  h.imp fun _ hv => hv.imp fun _ hfs => hfs.imp fun _ ht => ht.imp fun _ hp => ⟨hsub _ hp.1, hp.2⟩

private theorem lift_recvInterim {l₁ l₂ : List Http1Spec.ClientEvent} {st_c : U16}
    (hsub : ∀ e, e ∈ l₁ → e ∈ l₂)
    (h : ∃ m v fs, Http1Spec.ClientEvent.recvResponse m st_c.val v fs false ∈ l₁ ∧
      Http1Spec.isInformational st_c.val = true) :
    ∃ m v fs, Http1Spec.ClientEvent.recvResponse m st_c.val v fs false ∈ l₂ ∧
      Http1Spec.isInformational st_c.val = true :=
  h.imp fun _ hv => hv.imp fun _ hfs => hfs.imp fun _ hp => ⟨hsub _ hp.1, hp.2⟩

private theorem server_command_step_log
    {B H K C : Type} {HEAD LINES PENDING USER WIRE : Usize}
    (aR : core.convert.AsRef B (Slice U8)) (aM : core.convert.AsMut B (Slice U8))
    (cB : core.clone.Clone B) (hH : fields.Head H)
    (kK : fictionet_proto_http1.http1.send.Knowledge K) (cC : Clock C)
    {ch : Http1Spec.Choices} {config : Config}
    {ctx : ServerCtx ch config HEAD LINES}
    {s s' : Http1 B H K C HEAD LINES PENDING USER WIRE} {log : List Http1Spec.ServerEvent}
    (hI : ServerInv ctx s log) (cmd : Command B H)
    (h : rules.Http1.command aR aM cB hH kK cC s cmd = ok s') :
    ∃ evs : List Http1Spec.ServerEvent,
      (∀ e ∈ evs, match e with | .recvRequest .. => False | _ => True) ∧
      ServerInv ctx s' (log ++ evs) ∧
      ((s.user.len.val + 1 ≤ USER.val →
          s'.user.len.val = s.user.len.val + 1 ∧
          ∃ r, s'.user.slots.val[
              if s.user.head.val + s.user.len.val < USER.val
              then s.user.head.val + s.user.len.val
              else s.user.head.val + s.user.len.val - USER.val]? =
            some (some (Event.Refused r))) ∨
       (match (generalizing := false) cmd with
        | .Process n => ∃ k, k % 2 ^ 64 = n.val ∧ Http1Spec.ServerEvent.process k ∈ log ++ evs
        | .Processed n => ∃ k, k % 2 ^ 64 = n.val ∧ Http1Spec.ServerEvent.finishProcessing k ∈ log ++ evs
        | .Response _ _ _ st_c _ _ _ _ => ∃ k c, Http1Spec.ServerEvent.sendResponse k st_c.val c ∈ log ++ evs
        | .Close => Http1Spec.ServerEvent.close ∈ log ++ evs
        | _ => True)) := by
  cases cmd with
  | Process _ =>
    obtain ⟨evs, hnr, hI', hact⟩ := server_command_step aR aM cB hH kK cC hI _ h
    exact ⟨evs, hnr, hI', hact.imp id fun ⟨k, hm, hevs⟩ => ⟨k, hm, by rw [hevs]; simp⟩⟩
  | Processed _ =>
    obtain ⟨evs, hnr, hI', hact⟩ := server_command_step aR aM cB hH kK cC hI _ h
    exact ⟨evs, hnr, hI', hact.imp id fun ⟨k, hm, hevs⟩ => ⟨k, hm, by rw [hevs]; simp⟩⟩
  | Response _ _ _ _ _ _ _ _ =>
    obtain ⟨evs, hnr, hI', hact⟩ := server_command_step aR aM cB hH kK cC hI _ h
    exact ⟨evs, hnr, hI', hact.imp id fun ⟨k, c, hm⟩ => ⟨k, c, List.mem_append_right log hm⟩⟩
  | Close =>
    obtain ⟨evs, hnr, hI', hact⟩ := server_command_step aR aM cB hH kK cC hI _ h
    exact ⟨evs, hnr, hI', hact⟩
  | Request _ _ _ _ _ _ _ _ | Content _ | Finish | FinishWith _ _ =>
    obtain ⟨evs, hnr, hI', hact⟩ := server_command_step aR aM cB hH kK cC hI _ h
    exact ⟨evs, hnr, hI', hact.imp id fun _ => trivial⟩

private theorem client_command_step_log
    {B H K C : Type} {HEAD LINES PENDING USER WIRE : Usize}
    (aR : core.convert.AsRef B (Slice U8)) (aM : core.convert.AsMut B (Slice U8))
    (cB : core.clone.Clone B) (hH : fields.Head H)
    (kK : fictionet_proto_http1.http1.send.Knowledge K) (cC : Clock C)
    {ch : Http1Spec.Choices} {config : Config}
    {ctx : ClientCtx ch config HEAD LINES}
    {s s' : Http1 B H K C HEAD LINES PENDING USER WIRE} {log : List Http1Spec.ClientEvent}
    (hI : ClientInvFull ctx s log) (cmd : Command B H)
    (h : rules.Http1.command aR aM cB hH kK cC s cmd = ok s') :
    ∃ evs : List Http1Spec.ClientEvent,
      ClientInvFull ctx s' (log ++ evs) ∧
      ((s.user.len.val + 1 ≤ USER.val →
          s'.user.len.val = s.user.len.val + 1 ∧
          ∃ r, s'.user.slots.val[
              if s.user.head.val + s.user.len.val < USER.val
              then s.user.head.val + s.user.len.val
              else s.user.head.val + s.user.len.val - USER.val]? =
            some (some (Event.Refused r))) ∨
       (match (generalizing := false) cmd with
        | .Request head _ method _ _ _ _ _ =>
          ∃ oc meth c, hH.octets head = ok oc ∧
            fields.part oc method.start method.end = ok meth ∧
            Http1Spec.ClientEvent.sendRequest (meth.val.map fun b => UInt8.ofNat b.val) c ∈ log ++ evs
        | _ => True)) := by
  cases cmd with
  | Request _ _ _ _ _ _ _ _ =>
    obtain ⟨evs, hI', hact⟩ := client_command_step aR aM cB hH kK cC hI _ h
    exact ⟨evs, hI', hact.imp id (lift_sendRequest hH (fun _ => List.mem_append_right log))⟩
  | Response _ _ _ _ _ _ _ _ | Content _ | Finish | FinishWith _ _ | Process _ | Processed _ | Close =>
    obtain ⟨evs, hI', hact⟩ := client_command_step aR aM cB hH kK cC hI _ h
    exact ⟨evs, hI', hact.imp id fun _ => trivial⟩

private structure ServerRunInv
    {B H K C : Type} {HEAD LINES PENDING USER WIRE : Usize}
    {ch : Http1Spec.Choices} {config : Config}
    (ctx : ServerCtx ch config HEAD LINES)
    (st : Nat → Http1 B H K C HEAD LINES PENDING USER WIRE) (kind : Nat → Nat)
    (cmd : Nat → Command B H) (N : Nat) (log : List Http1Spec.ServerEvent) : Prop where
  inv : ServerInv ctx (st N) log
  no_adv : (∀ i < N, kind i ≠ 2) →
    ∀ k m v fs, Http1Spec.ServerEvent.recvRequest k m v fs ∉ log
  on_adv : ∀ i < N, kind i = 2 →
    ∀ num, Event.RequestHead num ∈ Http1EngineLengthBody.madeOf (st i).user (st (i + 1)).user →
      ∃ k m v fs, Http1Spec.ServerEvent.recvRequest k m v fs ∈ log ∧ k % 2 ^ 64 = num.val
  on_cmd : ∀ i < N, kind i = 3 →
    (((st i).user.len.val + 1 ≤ USER.val →
        (st (i + 1)).user.len.val = (st i).user.len.val + 1 ∧
        ∃ r, (st (i + 1)).user.slots.val[
            if (st i).user.head.val + (st i).user.len.val < USER.val
            then (st i).user.head.val + (st i).user.len.val
            else (st i).user.head.val + (st i).user.len.val - USER.val]? =
          some (some (Event.Refused r))) ∨
     (match cmd i with
      | .Process n => ∃ k, k % 2 ^ 64 = n.val ∧ Http1Spec.ServerEvent.process k ∈ log
      | .Processed n => ∃ k, k % 2 ^ 64 = n.val ∧ Http1Spec.ServerEvent.finishProcessing k ∈ log
      | .Response _ _ _ st_c _ _ _ _ => ∃ k c, Http1Spec.ServerEvent.sendResponse k st_c.val c ∈ log
      | .Close => Http1Spec.ServerEvent.close ∈ log
      | _ => True))

private theorem server_run_inv
    {B H K C : Type} {HEAD LINES PENDING USER WIRE : Usize}
    (aR : core.convert.AsRef B (Slice U8)) (aM : core.convert.AsMut B (Slice U8))
    (cB : core.clone.Clone B) (hH : fields.Head H)
    (kK : fictionet_proto_http1.http1.send.Knowledge K) (cC : Clock C)
    {ch : Http1Spec.Choices} {config : Config}
    (ctx : ServerCtx ch config HEAD LINES)
    (st : Nat → Http1 B H K C HEAD LINES PENDING USER WIRE) (kind : Nat → Nat)
    (now : Nat → fictionet_core.Time) (ev : Nat → fictionet_interface_byte_stream.Event B)
    (cmd : Nat → Command B H) (did : Nat → Bool)
    (up : Nat → Option (Event B)) (down : Nat → Option (fictionet_interface_byte_stream.Command B))
    (h0 : ServerInv ctx (st 0) []) :
    ∀ N,
      (∀ i < N, match kind i with
        | 0 => rules.Http1.time aR aM cB hH kK cC (st i) (now i) = ok (st (i + 1))
        | 1 => rules.Http1.room_below aR aM cB hH kK cC (st i) = ok true ∧
               rules.Http1.take_below aR aM cB hH kK cC (st i) (ev i) = ok (st (i + 1))
        | 2 => rules.Http1.advance aR aM cB hH kK cC (st i) = ok (did i, st (i + 1))
        | 3 => rules.Http1.takes_command aR aM cB hH kK cC (st i) = ok true ∧
               rules.Http1.command aR aM cB hH kK cC (st i) (cmd i) = ok (st (i + 1))
        | 4 => Http1.Insts.Fictionet_codecMachineSourceUpEvent.next aR aM cB hH kK cC (st i)
                 = ok (up i, st (i + 1))
        | _ => Http1.Insts.Fictionet_codecMachineSourceDownCommand.next aR aM cB hH kK cC (st i)
                 = ok (down i, st (i + 1))) →
      ∃ log : List Http1Spec.ServerEvent, ServerRunInv ctx st kind cmd N log := by
  intro N
  induction N with
  | zero =>
    intro _
    exact ⟨[], {
      inv := h0
      no_adv := fun _ _ _ _ _ hm => by cases hm
      on_adv := fun i hi => absurd hi (Nat.not_lt_zero i)
      on_cmd := fun i hi => absurd hi (Nat.not_lt_zero i)
    }⟩
  | succ n ih =>
    intro hrun
    obtain ⟨log, hR⟩ := ih (fun i hi => hrun i (Nat.lt_succ_of_lt hi))
    have hI := hR.inv; have hno2 := hR.no_adv; have hadv := hR.on_adv; have hcmd := hR.on_cmd
    have hstep := hrun n (Nat.lt_succ_self n)
    have lift_adv : ∀ (evs : List Http1Spec.ServerEvent) (i : Nat), i < n → kind i = 2 →
        ∀ num, Event.RequestHead num ∈ Http1EngineLengthBody.madeOf (st i).user (st (i + 1)).user →
          ∃ k m v fs, Http1Spec.ServerEvent.recvRequest k m v fs ∈ log ++ evs ∧ k % 2 ^ 64 = num.val :=
      fun evs i hi hk2 num hm => lift_recvRequest (fun _ => List.mem_append_left evs) (hadv i hi hk2 num hm)
    have lift_cmd : ∀ (evs : List Http1Spec.ServerEvent) (i : Nat), i < n → kind i = 3 →
        (((st i).user.len.val + 1 ≤ USER.val →
            (st (i + 1)).user.len.val = (st i).user.len.val + 1 ∧
            ∃ r, (st (i + 1)).user.slots.val[
                if (st i).user.head.val + (st i).user.len.val < USER.val
                then (st i).user.head.val + (st i).user.len.val
                else (st i).user.head.val + (st i).user.len.val - USER.val]? =
              some (some (Event.Refused r))) ∨
         (match cmd i with
          | .Process n' => ∃ k, k % 2 ^ 64 = n'.val ∧ Http1Spec.ServerEvent.process k ∈ log ++ evs
          | .Processed n' => ∃ k, k % 2 ^ 64 = n'.val ∧ Http1Spec.ServerEvent.finishProcessing k ∈ log ++ evs
          | .Response _ _ _ st_c _ _ _ _ => ∃ k c, Http1Spec.ServerEvent.sendResponse k st_c.val c ∈ log ++ evs
          | .Close => Http1Spec.ServerEvent.close ∈ log ++ evs
          | _ => True)) := by
      intro evs i hi hk3
      rcases hcmd i hi hk3 with href | hact
      · exact Or.inl href
      · refine Or.inr ?_
        cases hci : cmd i <;> rw [hci] at hact
        · exact trivial
        · obtain ⟨k, c, hm⟩ := hact; exact ⟨k, c, List.mem_append_left evs hm⟩
        · exact trivial
        · exact trivial
        · exact trivial
        · obtain ⟨k, hmod, hm⟩ := hact; exact ⟨k, hmod, List.mem_append_left evs hm⟩
        · obtain ⟨k, hmod, hm⟩ := hact; exact ⟨k, hmod, List.mem_append_left evs hm⟩
        · exact List.mem_append_left evs hact
    have quiet_step : ∀ (hkn : kind n ≠ 2) (hkn3 : kind n ≠ 3) (hI' : ServerInv ctx (st (n + 1)) log),
        ∃ log', ServerRunInv ctx st kind cmd (n + 1) log' := fun hkn hkn3 hI' =>
      ⟨log, {
        inv := hI'
        no_adv := fun hno => hno2 (fun i hi => hno i (Nat.lt_succ_of_lt hi))
        on_adv := fun i hi hk2 => by
          rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
          · exact hadv i hlt hk2
          · exact absurd hk2 hkn
        on_cmd := fun i hi hk3 => by
          rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
          · exact hcmd i hlt hk3
          · exact absurd hk3 hkn3
      }⟩
    cases hkn : kind n with
    | zero =>
      rw [hkn] at hstep
      exact quiet_step (by simp [hkn]) (by simp [hkn]) (server_time_step aR aM cB hH kK cC hI (now n) hstep)
    | succ k1 =>
      cases k1 with
      | zero =>
        rw [hkn] at hstep
        exact quiet_step (by simp [hkn]) (by simp [hkn]) (server_take_below_step aR aM cB hH kK cC hI (ev n) hstep.2)
      | succ k2 =>
        cases k2 with
        | zero =>
          rw [hkn] at hstep
          obtain ⟨hadv_p⟩ := server_advance_step aR aM cB hH kK cC hI (did n) hstep
          refine ⟨log ++ hadv_p.evs, {
            inv := hadv_p.inv
            no_adv := fun hno => absurd hkn (hno n (Nat.lt_succ_self n))
            on_adv := fun i hi hk2 => by
              rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
              · exact lift_adv hadv_p.evs i hlt hk2
              · intro num hm
                rw [Http1EngineLengthBody.madeOf_pushed hadv_p.pushed] at hm
                obtain ⟨hlog⟩ := hadv_p.on_req num hm
                exists hlog.k, hlog.m, hlog.v, hlog.fs
                exact ⟨List.mem_append_right log hlog.mem, hlog.num_eq⟩
            on_cmd := fun i hi hk3 => by
              rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
              · exact lift_cmd hadv_p.evs i hlt hk3
              · rw [hkn] at hk3; cases hk3
          }⟩
        | succ k3 =>
          cases k3 with
          | zero =>
            rw [hkn] at hstep
            obtain ⟨evs, hnoreq, hI', hact⟩ := server_command_step_log aR aM cB hH kK cC hI (cmd n) hstep.2
            refine ⟨log ++ evs, {
              inv := hI'
              no_adv := fun hno k m v fs hm => by
                rcases List.mem_append.mp hm with h1 | h2
                · exact hno2 (fun i hi => hno i (Nat.lt_succ_of_lt hi)) k m v fs h1
                · exact hnoreq _ h2
              on_adv := fun i hi hk2 => by
                rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
                · exact lift_adv evs i hlt hk2
                · rw [hkn] at hk2; cases hk2
              on_cmd := fun i hi hk3 => by
                rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
                · exact lift_cmd evs i hlt hk3
                · exact hact
            }⟩
          | succ k4 =>
            cases k4 with
            | zero =>
              rw [hkn] at hstep
              exact quiet_step (by simp [hkn]) (by simp [hkn]) (server_pull_step aR aM cB hH kK cC hI hstep)
            | succ _ =>
              rw [hkn] at hstep
              exact quiet_step (by simp [hkn]) (by simp [hkn]) (server_give_down_step aR aM cB hH kK cC hI hstep)

private structure ClientRunInv
    {B H K C : Type} {HEAD LINES PENDING USER WIRE : Usize}
    (hH : fields.Head H)
    {ch : Http1Spec.Choices} {config : Config}
    (ctx : ClientCtx ch config HEAD LINES)
    (st : Nat → Http1 B H K C HEAD LINES PENDING USER WIRE) (kind : Nat → Nat)
    (cmd : Nat → Command B H) (N : Nat) (log : List Http1Spec.ClientEvent) : Prop where
  inv : ClientInvFull ctx (st N) log
  no_cmd : (∀ i < N, kind i ≠ 3) →
    ∀ m c, Http1Spec.ClientEvent.sendRequest m c ∉ log
  on_adv : ∀ i < N, kind i = 2 →
    (∀ num st_c eff, Event.ResponseHead num st_c eff ∈
        Http1EngineLengthBody.madeOf (st i).user (st (i + 1)).user →
      ∃ m v fs t, Http1Spec.ClientEvent.recvResponse m st_c.val v fs t ∈ log ∧
        Http1Spec.isInformational st_c.val = false) ∧
    (∀ num st_c eff, Event.Interim num st_c eff ∈
        Http1EngineLengthBody.madeOf (st i).user (st (i + 1)).user →
      ∃ m v fs, Http1Spec.ClientEvent.recvResponse m st_c.val v fs false ∈ log ∧
        Http1Spec.isInformational st_c.val = true)
  on_cmd : ∀ i < N, kind i = 3 →
    (((st i).user.len.val + 1 ≤ USER.val →
        (st (i + 1)).user.len.val = (st i).user.len.val + 1 ∧
        ∃ r, (st (i + 1)).user.slots.val[
            if (st i).user.head.val + (st i).user.len.val < USER.val
            then (st i).user.head.val + (st i).user.len.val
            else (st i).user.head.val + (st i).user.len.val - USER.val]? =
          some (some (Event.Refused r))) ∨
     (match cmd i with
      | .Request head _ method _ _ _ _ _ =>
        ∃ oc meth c, hH.octets head = ok oc ∧
          fields.part oc method.start method.end = ok meth ∧
          Http1Spec.ClientEvent.sendRequest (meth.val.map fun b => UInt8.ofNat b.val) c ∈ log
      | _ => True))

private theorem client_run_inv
    {B H K C : Type} {HEAD LINES PENDING USER WIRE : Usize}
    (aR : core.convert.AsRef B (Slice U8)) (aM : core.convert.AsMut B (Slice U8))
    (cB : core.clone.Clone B) (hH : fields.Head H)
    (kK : fictionet_proto_http1.http1.send.Knowledge K) (cC : Clock C)
    {ch : Http1Spec.Choices} {config : Config}
    (ctx : ClientCtx ch config HEAD LINES)
    (st : Nat → Http1 B H K C HEAD LINES PENDING USER WIRE) (kind : Nat → Nat)
    (now : Nat → fictionet_core.Time) (ev : Nat → fictionet_interface_byte_stream.Event B)
    (cmd : Nat → Command B H) (did : Nat → Bool)
    (up : Nat → Option (Event B)) (down : Nat → Option (fictionet_interface_byte_stream.Command B))
    (h0 : ClientInvFull ctx (st 0) []) :
    ∀ N,
      (∀ i < N, match kind i with
        | 0 => rules.Http1.time aR aM cB hH kK cC (st i) (now i) = ok (st (i + 1))
        | 1 => rules.Http1.room_below aR aM cB hH kK cC (st i) = ok true ∧
               rules.Http1.take_below aR aM cB hH kK cC (st i) (ev i) = ok (st (i + 1))
        | 2 => rules.Http1.advance aR aM cB hH kK cC (st i) = ok (did i, st (i + 1))
        | 3 => rules.Http1.takes_command aR aM cB hH kK cC (st i) = ok true ∧
               rules.Http1.command aR aM cB hH kK cC (st i) (cmd i) = ok (st (i + 1))
        | 4 => Http1.Insts.Fictionet_codecMachineSourceUpEvent.next aR aM cB hH kK cC (st i)
                 = ok (up i, st (i + 1))
        | _ => Http1.Insts.Fictionet_codecMachineSourceDownCommand.next aR aM cB hH kK cC (st i)
                 = ok (down i, st (i + 1))) →
      ∃ log : List Http1Spec.ClientEvent, ClientRunInv hH ctx st kind cmd N log := by
  intro N
  induction N with
  | zero =>
    intro _
    exact ⟨[], {
      inv := h0
      no_cmd := fun _ _ _ hm => by cases hm
      on_adv := fun i hi => absurd hi (Nat.not_lt_zero i)
      on_cmd := fun i hi => absurd hi (Nat.not_lt_zero i)
    }⟩
  | succ n ih =>
    intro hrun
    obtain ⟨log, hR⟩ := ih (fun i hi => hrun i (Nat.lt_succ_of_lt hi))
    have hI := hR.inv; have hno3 := hR.no_cmd; have hadv := hR.on_adv; have hcmd := hR.on_cmd
    have hstep := hrun n (Nat.lt_succ_self n)
    have lift_adv : ∀ (evs : List Http1Spec.ClientEvent) (i : Nat), i < n → kind i = 2 →
        (∀ num st_c eff, Event.ResponseHead num st_c eff ∈
            Http1EngineLengthBody.madeOf (st i).user (st (i + 1)).user →
          ∃ m v fs t, Http1Spec.ClientEvent.recvResponse m st_c.val v fs t ∈ log ++ evs ∧
            Http1Spec.isInformational st_c.val = false) ∧
        (∀ num st_c eff, Event.Interim num st_c eff ∈
            Http1EngineLengthBody.madeOf (st i).user (st (i + 1)).user →
          ∃ m v fs, Http1Spec.ClientEvent.recvResponse m st_c.val v fs false ∈ log ++ evs ∧
            Http1Spec.isInformational st_c.val = true) := by
      intro evs i hi hk2
      obtain ⟨hr, hint⟩ := hadv i hi hk2
      exact ⟨fun num st_c eff hm => lift_recvResponse (fun _ => List.mem_append_left evs) (hr num st_c eff hm),
        fun num st_c eff hm => lift_recvInterim (fun _ => List.mem_append_left evs) (hint num st_c eff hm)⟩
    have lift_cmd : ∀ (evs : List Http1Spec.ClientEvent) (i : Nat), i < n → kind i = 3 →
        (((st i).user.len.val + 1 ≤ USER.val →
            (st (i + 1)).user.len.val = (st i).user.len.val + 1 ∧
            ∃ r, (st (i + 1)).user.slots.val[
                if (st i).user.head.val + (st i).user.len.val < USER.val
                then (st i).user.head.val + (st i).user.len.val
                else (st i).user.head.val + (st i).user.len.val - USER.val]? =
              some (some (Event.Refused r))) ∨
         (match cmd i with
          | .Request head _ method _ _ _ _ _ =>
            ∃ oc meth c, hH.octets head = ok oc ∧
              fields.part oc method.start method.end = ok meth ∧
              Http1Spec.ClientEvent.sendRequest (meth.val.map fun b => UInt8.ofNat b.val) c ∈ log ++ evs
          | _ => True)) := by
      intro evs i hi hk3
      rcases hcmd i hi hk3 with href | hact
      · exact Or.inl href
      · refine Or.inr ?_
        cases hci : cmd i <;> rw [hci] at hact
        · exact lift_sendRequest hH (fun _ => List.mem_append_left evs) hact
        all_goals exact trivial
    have quiet_step : ∀ (hkn2 : kind n ≠ 2) (hkn3 : kind n ≠ 3) (hI' : ClientInvFull ctx (st (n + 1)) log),
        ∃ log', ClientRunInv hH ctx st kind cmd (n + 1) log' := fun hkn2 hkn3 hI' =>
      ⟨log, {
        inv := hI'
        no_cmd := fun hno => hno3 (fun i hi => hno i (Nat.lt_succ_of_lt hi))
        on_adv := fun i hi hk2 => by
          rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
          · exact hadv i hlt hk2
          · exact absurd hk2 hkn2
        on_cmd := fun i hi hk3 => by
          rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
          · exact hcmd i hlt hk3
          · exact absurd hk3 hkn3
      }⟩
    cases hkn : kind n with
    | zero =>
      rw [hkn] at hstep
      exact quiet_step (by simp [hkn]) (by simp [hkn]) (client_time_step aR aM cB hH kK cC hI (now n) hstep)
    | succ k1 =>
      cases k1 with
      | zero =>
        rw [hkn] at hstep
        exact quiet_step (by simp [hkn]) (by simp [hkn]) (client_take_below_step aR aM cB hH kK cC hI (ev n) hstep.2)
      | succ k2 =>
        cases k2 with
        | zero =>
          rw [hkn] at hstep
          obtain ⟨hadv_p⟩ := client_advance_step aR aM cB hH kK cC hI (did n) hstep
          obtain ⟨hpush⟩ := hadv_p.push
          refine ⟨log ++ hadv_p.evs, {
            inv := hadv_p.inv
            no_cmd := fun hno m c hm => by
              rcases List.mem_append.mp hm with h1 | h2
              · exact hno3 (fun i hi => hno i (Nat.lt_succ_of_lt hi)) m c h1
              · exact hadv_p.no_send _ h2
            on_adv := fun i hi hk2 => by
              rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
              · exact lift_adv hadv_p.evs i hlt hk2
              · refine ⟨fun num st_c eff hm => ?_, fun num st_c eff hm => ?_⟩
                · rw [Http1EngineLengthBody.madeOf_pushed hpush.pushed] at hm
                  obtain ⟨hlog⟩ := hpush.on_resp num st_c eff hm
                  exists hlog.m, hlog.v, hlog.fs, hlog.t
                  exact ⟨List.mem_append_right log hlog.mem, hlog.not_info⟩
                · rw [Http1EngineLengthBody.madeOf_pushed hpush.pushed] at hm
                  obtain ⟨hlog⟩ := hpush.on_interim num st_c eff hm
                  exists hlog.m, hlog.v, hlog.fs
                  exact ⟨List.mem_append_right log hlog.mem, hlog.is_info⟩
            on_cmd := fun i hi hk3 => by
              rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
              · exact lift_cmd hadv_p.evs i hlt hk3
              · rw [hkn] at hk3; cases hk3
          }⟩
        | succ k3 =>
          cases k3 with
          | zero =>
            rw [hkn] at hstep
            obtain ⟨evs, hI', hact⟩ := client_command_step_log aR aM cB hH kK cC hI (cmd n) hstep.2
            refine ⟨log ++ evs, {
              inv := hI'
              no_cmd := fun hno => absurd hkn (hno n (Nat.lt_succ_self n))
              on_adv := fun i hi hk2 => by
                rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
                · exact lift_adv evs i hlt hk2
                · rw [hkn] at hk2; cases hk2
              on_cmd := fun i hi hk3 => by
                rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
                · exact lift_cmd evs i hlt hk3
                · exact hact
            }⟩
          | succ k4 =>
            cases k4 with
            | zero =>
              rw [hkn] at hstep
              exact quiet_step (by simp [hkn]) (by simp [hkn]) (client_pull_step aR aM cB hH kK cC hI hstep)
            | succ _ =>
              rw [hkn] at hstep
              exact quiet_step (by simp [hkn]) (by simp [hkn]) (client_give_down_step aR aM cB hH kK cC hI hstep)

/-- Every run of an HTTP/1.1 server engine from `Http1::new` refines a valid RFC 9112
server connection trace (`Http1Spec.ServerTraceOk`), together with the `codec::SM` entry
decompositions over the byte-stream and command interfaces. -/
theorem http1_server_meets_rfc
    {B H K C : Type} {HEAD LINES PENDING USER WIRE : Usize}
    (aR : core.convert.AsRef B (Slice U8)) (aM : core.convert.AsMut B (Slice U8))
    (cB : core.clone.Clone B) (hH : fields.Head H)
    (kK : fictionet_proto_http1.http1.send.Knowledge K) (cC : Clock C)
    (ch : Http1Spec.Choices) (config : Config) (knowledge : K) (clock : C)
    (hS : Http1Spec.Ref.StrictServer ch)
    (hinv : ch.invalidTeUntilClose = false)
    (hka : ch.honorKeepAlive = true)
    (hmc : config.decoder.max_content.val = ch.maxContent)
    (hHu : HEAD.val < Usize.max)
    (hsegMax : config.stream_segment.val < Usize.max)
    (s0 : Http1 B H K C HEAD LINES PENDING USER WIRE)
    (hnew : Http1.new HEAD LINES PENDING USER WIRE aR aM cB hH kK cC config true knowledge clock
      = ok (some s0)) :
    (∀ (N : Nat) (st : Nat → Http1 B H K C HEAD LINES PENDING USER WIRE) (kind : Nat → Nat)
       (now : Nat → fictionet_core.Time) (ev : Nat → fictionet_interface_byte_stream.Event B)
       (cmd : Nat → Command B H) (did : Nat → Bool)
       (up : Nat → Option (Event B)) (down : Nat → Option (fictionet_interface_byte_stream.Command B)),
       st 0 = s0 →
       (∀ i < N, match kind i with
         | 0 => rules.Http1.time aR aM cB hH kK cC (st i) (now i) = ok (st (i + 1))
         | 1 => rules.Http1.room_below aR aM cB hH kK cC (st i) = ok true ∧
                rules.Http1.take_below aR aM cB hH kK cC (st i) (ev i) = ok (st (i + 1))
         | 2 => rules.Http1.advance aR aM cB hH kK cC (st i) = ok (did i, st (i + 1))
         | 3 => rules.Http1.takes_command aR aM cB hH kK cC (st i) = ok true ∧
                rules.Http1.command aR aM cB hH kK cC (st i) (cmd i) = ok (st (i + 1))
         | 4 => Http1.Insts.Fictionet_codecMachineSourceUpEvent.next aR aM cB hH kK cC (st i)
                  = ok (up i, st (i + 1))
         | _ => Http1.Insts.Fictionet_codecMachineSourceDownCommand.next aR aM cB hH kK cC (st i)
                  = ok (down i, st (i + 1))) →
       ∃ log : List Http1Spec.ServerEvent,
         Http1Spec.ServerTraceOk ch true (fun _ => false) log ∧
         ((st N).connection.live = false → Http1Spec.ServerEvent.close ∈ log) ∧
         ((∀ i < N, kind i ≠ 2) →
           ∀ k m v fs, Http1Spec.ServerEvent.recvRequest k m v fs ∉ log) ∧
         (∀ i < N, kind i = 2 →
           ∀ num, Event.RequestHead num ∈
               ((List.range ((st (i + 1)).user.len.val - (st i).user.len.val)).filterMap fun j =>
                 match (st (i + 1)).user.slots.val[
                     if (st i).user.head.val + ((st i).user.len.val + j) < USER.val
                     then (st i).user.head.val + ((st i).user.len.val + j)
                     else (st i).user.head.val + ((st i).user.len.val + j) - USER.val]? with
                 | some (some e) => some e
                 | _ => none) →
             ∃ k m v fs, Http1Spec.ServerEvent.recvRequest k m v fs ∈ log ∧ k % 2 ^ 64 = num.val) ∧
         (∀ i < N, kind i = 3 →
           (((st i).user.len.val + 1 ≤ USER.val →
               (st (i + 1)).user.len.val = (st i).user.len.val + 1 ∧
               ∃ r, (st (i + 1)).user.slots.val[
                   if (st i).user.head.val + (st i).user.len.val < USER.val
                   then (st i).user.head.val + (st i).user.len.val
                   else (st i).user.head.val + (st i).user.len.val - USER.val]? =
                 some (some (Event.Refused r))) ∨
            (match cmd i with
             | .Process n => ∃ k, k % 2 ^ 64 = n.val ∧ Http1Spec.ServerEvent.process k ∈ log
             | .Processed n => ∃ k, k % 2 ^ 64 = n.val ∧ Http1Spec.ServerEvent.finishProcessing k ∈ log
             | .Response _ _ _ st_c _ _ _ _ => ∃ k c, Http1Spec.ServerEvent.sendResponse k st_c.val c ∈ log
             | .Close => Http1Spec.ServerEvent.close ∈ log
             | _ => True)))) ∧
    (∀ (s s' : Http1 B H K C HEAD LINES PENDING USER WIRE) (t : fictionet_core.Time) (I : Type)
       (inst : fictionet_codec.machine.Source I
         (fictionet_codec.machine.Up (fictionet_interface_byte_stream.Event B)))
       (src src' : I) (w : Option fictionet_core.Time),
       Http1.Insts.Fictionet_codecMachineSMUpEvent.step aR aM cB hH kK cC inst s t src = ok (w, s', src') →
       ∃ (L : Nat) (st : Nat → Http1 B H K C HEAD LINES PENDING USER WIRE) (kind : Nat → Nat)
         (now : Nat → fictionet_core.Time) (ev : Nat → fictionet_interface_byte_stream.Event B)
         (did : Nat → Bool) (items : List (fictionet_interface_byte_stream.Event B)) (ss : Nat → I),
         0 < L ∧ st 0 = s ∧ st L = s' ∧ kind 0 = 0 ∧ now 0 = t ∧
         (∀ i < L, match kind i with
           | 0 => rules.Http1.time aR aM cB hH kK cC (st i) (now i) = ok (st (i + 1))
           | 1 => rules.Http1.room_below aR aM cB hH kK cC (st i) = ok true ∧
                  rules.Http1.take_below aR aM cB hH kK cC (st i) (ev i) = ok (st (i + 1))
           | 2 => rules.Http1.advance aR aM cB hH kK cC (st i) = ok (did i, st (i + 1))
           | _ => False) ∧
         ((List.range L).filter fun i => kind i = 1).map ev = items ∧
         ss 0 = src ∧
         (∀ k (hk : k < items.length), inst.next (ss k) = ok (some items[k], ss (k + 1))) ∧
         (src' = ss items.length ∨ inst.next (ss items.length) = ok (none, src'))) ∧
    (∀ (s s' : Http1 B H K C HEAD LINES PENDING USER WIRE) (t : fictionet_core.Time) (J : Type)
       (inst : fictionet_codec.machine.Source J (fictionet_codec.machine.Down (Command B H)))
       (src src' : J) (w : Option fictionet_core.Time),
       Http1.Insts.Fictionet_codecMachineSMDownCommand.step aR aM cB hH kK cC inst s t src
         = ok (w, s', src') →
       ∃ (L : Nat) (st : Nat → Http1 B H K C HEAD LINES PENDING USER WIRE) (kind : Nat → Nat)
         (now : Nat → fictionet_core.Time) (cmd : Nat → Command B H)
         (did : Nat → Bool) (items : List (Command B H)) (ss : Nat → J),
         0 < L ∧ st 0 = s ∧ st L = s' ∧ kind 0 = 0 ∧ now 0 = t ∧
         (∀ i < L, match kind i with
           | 0 => rules.Http1.time aR aM cB hH kK cC (st i) (now i) = ok (st (i + 1))
           | 2 => rules.Http1.advance aR aM cB hH kK cC (st i) = ok (did i, st (i + 1))
           | 3 => rules.Http1.takes_command aR aM cB hH kK cC (st i) = ok true ∧
                  rules.Http1.command aR aM cB hH kK cC (st i) (cmd i) = ok (st (i + 1))
           | _ => False) ∧
         ((List.range L).filter fun i => kind i = 3).map cmd = items ∧
         ss 0 = src ∧
         (∀ k (hk : k < items.length), inst.next (ss k) = ok (some items[k], ss (k + 1))) ∧
         (src' = ss items.length ∨ inst.next (ss items.length) = ok (none, src'))) := by
  refine ⟨?_, Http1EngineLengthBody.entry_below aR aM cB hH kK cC,
    Http1EngineLengthBody.entry_above aR aM cB hH kK cC⟩
  intro N st kind now ev cmd did up down h0 hrun
  obtain ⟨ctx, hI0⟩ := server_new_inv aR aM cB hH kK cC ch config knowledge clock
    hS hinv hka hmc hHu hsegMax s0 hnew
  obtain ⟨log, hR⟩ :=
    server_run_inv aR aM cB hH kK cC ctx st kind now ev cmd did up down (h0.symm ▸ hI0) N hrun
  refine ⟨log, hR.inv.trace_ok, ?_⟩
  exact ⟨fun hlf => hR.inv.closed_log (Or.inl hlf), hR.no_adv, hR.on_adv, hR.on_cmd⟩

/-- Every run of an HTTP/1.1 client engine from `Http1::new` refines a valid RFC 9112
client connection trace (`Http1Spec.ClientTraceOk`) and meets `Http1Spec.ClientStopOk`
whenever the connection is closed or not mid-body, together with the `codec::SM` entry
decompositions over the byte-stream and command interfaces. -/
theorem http1_client_meets_rfc
    {B H K C : Type} {HEAD LINES PENDING USER WIRE : Usize}
    (aR : core.convert.AsRef B (Slice U8)) (aM : core.convert.AsMut B (Slice U8))
    (cB : core.clone.Clone B) (hH : fields.Head H)
    (kK : fictionet_proto_http1.http1.send.Knowledge K) (cC : Clock C)
    (ch : Http1Spec.Choices) (config : Config) (knowledge : K) (clock : C)
    (hC : Http1Spec.Ref.StrictClient ch)
    (hka : ch.honorKeepAlive = true)
    (h0_empty : ch.emptyLinesBeforeResponse = 0)
    (hHU : HEAD.val + 2 ≤ Usize.max)
    (hsegMax : config.stream_segment.val < Usize.max)
    (s0 : Http1 B H K C HEAD LINES PENDING USER WIRE)
    (hnew : Http1.new HEAD LINES PENDING USER WIRE aR aM cB hH kK cC config false knowledge clock
      = ok (some s0)) :
    (∀ (N : Nat) (st : Nat → Http1 B H K C HEAD LINES PENDING USER WIRE) (kind : Nat → Nat)
       (now : Nat → fictionet_core.Time) (ev : Nat → fictionet_interface_byte_stream.Event B)
       (cmd : Nat → Command B H) (did : Nat → Bool)
       (up : Nat → Option (Event B)) (down : Nat → Option (fictionet_interface_byte_stream.Command B)),
       st 0 = s0 →
       (∀ i < N, match kind i with
         | 0 => rules.Http1.time aR aM cB hH kK cC (st i) (now i) = ok (st (i + 1))
         | 1 => rules.Http1.room_below aR aM cB hH kK cC (st i) = ok true ∧
                rules.Http1.take_below aR aM cB hH kK cC (st i) (ev i) = ok (st (i + 1))
         | 2 => rules.Http1.advance aR aM cB hH kK cC (st i) = ok (did i, st (i + 1))
         | 3 => rules.Http1.takes_command aR aM cB hH kK cC (st i) = ok true ∧
                rules.Http1.command aR aM cB hH kK cC (st i) (cmd i) = ok (st (i + 1))
         | 4 => Http1.Insts.Fictionet_codecMachineSourceUpEvent.next aR aM cB hH kK cC (st i)
                  = ok (up i, st (i + 1))
         | _ => Http1.Insts.Fictionet_codecMachineSourceDownCommand.next aR aM cB hH kK cC (st i)
                  = ok (down i, st (i + 1))) →
       ∃ log : List Http1Spec.ClientEvent,
         Http1Spec.ClientTraceOk ch config.failed_pipeline true log ∧
         (((st N).connection.live = false ∨ ∀ rd, (st N).read ≠ Read.Body rd) →
           Http1Spec.ClientStopOk ch config.failed_pipeline true log) ∧
         ((st N).connection.live = false → Http1Spec.ClientEvent.close ∈ log) ∧
         ((∀ i < N, kind i ≠ 3) →
           ∀ m c, Http1Spec.ClientEvent.sendRequest m c ∉ log) ∧
         (∀ i < N, kind i = 2 →
           (∀ num st_c eff, Event.ResponseHead num st_c eff ∈
               ((List.range ((st (i + 1)).user.len.val - (st i).user.len.val)).filterMap fun j =>
                 match (st (i + 1)).user.slots.val[
                     if (st i).user.head.val + ((st i).user.len.val + j) < USER.val
                     then (st i).user.head.val + ((st i).user.len.val + j)
                     else (st i).user.head.val + ((st i).user.len.val + j) - USER.val]? with
                 | some (some e) => some e
                 | _ => none) →
             ∃ m v fs t, Http1Spec.ClientEvent.recvResponse m st_c.val v fs t ∈ log ∧
               Http1Spec.isInformational st_c.val = false) ∧
           (∀ num st_c eff, Event.Interim num st_c eff ∈
               ((List.range ((st (i + 1)).user.len.val - (st i).user.len.val)).filterMap fun j =>
                 match (st (i + 1)).user.slots.val[
                     if (st i).user.head.val + ((st i).user.len.val + j) < USER.val
                     then (st i).user.head.val + ((st i).user.len.val + j)
                     else (st i).user.head.val + ((st i).user.len.val + j) - USER.val]? with
                 | some (some e) => some e
                 | _ => none) →
             ∃ m v fs, Http1Spec.ClientEvent.recvResponse m st_c.val v fs false ∈ log ∧
               Http1Spec.isInformational st_c.val = true)) ∧
         (∀ i < N, kind i = 3 →
           (((st i).user.len.val + 1 ≤ USER.val →
               (st (i + 1)).user.len.val = (st i).user.len.val + 1 ∧
               ∃ r, (st (i + 1)).user.slots.val[
                   if (st i).user.head.val + (st i).user.len.val < USER.val
                   then (st i).user.head.val + (st i).user.len.val
                   else (st i).user.head.val + (st i).user.len.val - USER.val]? =
                 some (some (Event.Refused r))) ∨
            (match cmd i with
             | .Request head _ method _ _ _ _ _ =>
               ∃ oc meth c, hH.octets head = ok oc ∧
                 fields.part oc method.start method.end = ok meth ∧
                 Http1Spec.ClientEvent.sendRequest (meth.val.map fun b => UInt8.ofNat b.val) c ∈ log
             | _ => True)))) ∧
    (∀ (s s' : Http1 B H K C HEAD LINES PENDING USER WIRE) (t : fictionet_core.Time) (I : Type)
       (inst : fictionet_codec.machine.Source I
         (fictionet_codec.machine.Up (fictionet_interface_byte_stream.Event B)))
       (src src' : I) (w : Option fictionet_core.Time),
       Http1.Insts.Fictionet_codecMachineSMUpEvent.step aR aM cB hH kK cC inst s t src = ok (w, s', src') →
       ∃ (L : Nat) (st : Nat → Http1 B H K C HEAD LINES PENDING USER WIRE) (kind : Nat → Nat)
         (now : Nat → fictionet_core.Time) (ev : Nat → fictionet_interface_byte_stream.Event B)
         (did : Nat → Bool) (items : List (fictionet_interface_byte_stream.Event B)) (ss : Nat → I),
         0 < L ∧ st 0 = s ∧ st L = s' ∧ kind 0 = 0 ∧ now 0 = t ∧
         (∀ i < L, match kind i with
           | 0 => rules.Http1.time aR aM cB hH kK cC (st i) (now i) = ok (st (i + 1))
           | 1 => rules.Http1.room_below aR aM cB hH kK cC (st i) = ok true ∧
                  rules.Http1.take_below aR aM cB hH kK cC (st i) (ev i) = ok (st (i + 1))
           | 2 => rules.Http1.advance aR aM cB hH kK cC (st i) = ok (did i, st (i + 1))
           | _ => False) ∧
         ((List.range L).filter fun i => kind i = 1).map ev = items ∧
         ss 0 = src ∧
         (∀ k (hk : k < items.length), inst.next (ss k) = ok (some items[k], ss (k + 1))) ∧
         (src' = ss items.length ∨ inst.next (ss items.length) = ok (none, src'))) ∧
    (∀ (s s' : Http1 B H K C HEAD LINES PENDING USER WIRE) (t : fictionet_core.Time) (J : Type)
       (inst : fictionet_codec.machine.Source J (fictionet_codec.machine.Down (Command B H)))
       (src src' : J) (w : Option fictionet_core.Time),
       Http1.Insts.Fictionet_codecMachineSMDownCommand.step aR aM cB hH kK cC inst s t src
         = ok (w, s', src') →
       ∃ (L : Nat) (st : Nat → Http1 B H K C HEAD LINES PENDING USER WIRE) (kind : Nat → Nat)
         (now : Nat → fictionet_core.Time) (cmd : Nat → Command B H)
         (did : Nat → Bool) (items : List (Command B H)) (ss : Nat → J),
         0 < L ∧ st 0 = s ∧ st L = s' ∧ kind 0 = 0 ∧ now 0 = t ∧
         (∀ i < L, match kind i with
           | 0 => rules.Http1.time aR aM cB hH kK cC (st i) (now i) = ok (st (i + 1))
           | 2 => rules.Http1.advance aR aM cB hH kK cC (st i) = ok (did i, st (i + 1))
           | 3 => rules.Http1.takes_command aR aM cB hH kK cC (st i) = ok true ∧
                  rules.Http1.command aR aM cB hH kK cC (st i) (cmd i) = ok (st (i + 1))
           | _ => False) ∧
         ((List.range L).filter fun i => kind i = 3).map cmd = items ∧
         ss 0 = src ∧
         (∀ k (hk : k < items.length), inst.next (ss k) = ok (some items[k], ss (k + 1))) ∧
         (src' = ss items.length ∨ inst.next (ss items.length) = ok (none, src'))) := by
  refine ⟨?_, Http1EngineLengthBody.entry_below aR aM cB hH kK cC,
    Http1EngineLengthBody.entry_above aR aM cB hH kK cC⟩
  intro N st kind now ev cmd did up down h0 hrun
  obtain ⟨ctx, hI0⟩ := client_new_inv aR aM cB hH kK cC ch config knowledge clock
    hC hka h0_empty hHU hsegMax s0 hnew
  obtain ⟨log, hR⟩ :=
    client_run_inv aR aM cB hH kK cC ctx st kind now ev cmd did up down (h0.symm ▸ hI0) N hrun
  refine ⟨log, hR.inv.trace_ok, hR.inv.stop_ok, ?_⟩
  exact ⟨fun hlf => hR.inv.closed_log (.dead hlf), hR.no_cmd, hR.on_adv, hR.on_cmd⟩

end Http1EngineRuns
