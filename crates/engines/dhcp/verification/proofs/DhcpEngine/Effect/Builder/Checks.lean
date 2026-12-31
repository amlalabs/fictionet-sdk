import FictionetEngineDhcp.Groups.builder_Builder_checked
import DhcpEngine.Effect.Builder.Store
import DhcpEngine.Effect.Client.Encode.Accept
import DhcpEngine.Effect.Values.Address
import DhcpEngine.Effect.Values.Span

/-! # What the builder's checks say

`Checked` collects what `builder.Builder.checked` found of the settings before
it answered with the waits. With the copy of them (`Copied`), a configuration's
messages fit and encode (`Copied.accepted`). -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp fictionet_proto_dhcp
open DhcpClientEncode (octs Accepted framingCode)
open DhcpEngineSend (keptBeforeDiscover)
open DhcpEngineValues (host_address_spec)
open DhcpAddress (num)

set_option autoImplicit false

namespace DhcpEffect

/-- The octets of an optional list's option. -/
def listOcts : Option (Slice U8) → Nat
  | none => 0
  | some x => octs x.val.length

/-- The octets of the client identifier's option. -/
def clientIdOcts (s : setup.Settings) : Nat :=
  match s.client_id with
  | .Absent => 0
  | .Hardware => octs (1 + (octetsOf s.hardware).length)
  | .Octets x => octs x.val.length

/-- What a message says of a lease time: its seconds, a part of one as a whole one and fewer than
0xffffffff, or no end. -/
def Says : LeaseTime → Duration → Prop
  | .Ends time, .Seconds n =>
    n.val = time.secs.val + (if time.nanos.val = 0 then 0 else 1) ∧ n.val < 4294967295
  | .NoEnd, .Infinity => True
  | _, _ => False

/-- The settings `builder.Builder.checked` lets through, and the waits it
answers with. -/
structure Checked (s : setup.Settings) (waits : setup.Waits) : Prop where
  hardware : (octetsOf s.hardware).length ≤ 16
  client_id : match s.client_id with
    | .Octets x => 2 ≤ x.val.length
    | _ => (octetsOf s.hardware).length ≠ 0
  request_list : ∀ x, s.request_list = some x →
    (∀ c ∈ x.val, c ≠ 0#u8 ∧ c ≠ 255#u8) ∧ x.val.filter keptBeforeDiscover ≠ []
  vendor_class : ∀ x, s.vendor_class = some x → x.val.length ≠ 0
  known_server : ∀ a, s.known_server = some a → Dhcp.hostAddress (UInt32.ofNat (num a).val) = true
  message_bytes : 576 ≤ s.message_bytes.val
  fits : 244 + clientIdOcts s +
    max (16 + (if s.requested_lease.isSome then 6 else 0) + listOcts s.request_list +
      listOcts s.vendor_class) 28 ≤ 548
  requested_lease : Option.Rel Says s.requested_lease waits.requested_lease
  bound_lease_least : waits.lease_s.val = s.bound_lease_least.seconds.val +
    if s.bound_lease_least.nanoseconds.val = 0 then 0 else 1

theorem hardware_length_ok (h : Hardware) :
    ∃ n, setup.Hardware.length h = ok n ∧ n.val = (octetsOf h).length := by
  unfold setup.Hardware.length
  cases h with
  | Ethernet address => exact ⟨address.to_slice.len, by simp [lift], by simp [octetsOf]⟩
  | Other kind address => exact ⟨_, rfl, rfl⟩

theorem identity_ok {s : setup.Settings} (run : builder.identity s = ok (.Ok ())) :
    (octetsOf s.hardware).length ≤ 16 ∧ match s.client_id with
      | .Octets x => 2 ≤ x.val.length
      | _ => (octetsOf s.hardware).length ≠ 0 := by
  obtain ⟨n, size, len⟩ := hardware_length_ok s.hardware
  unfold builder.identity at run
  rw [size, bind_ok] at run
  split at run
  · simp at run
  next small =>
  have small : n.val ≤ 16 := by
    have : ¬ builder.HARDWARE_MOST.val < n.val := small
    simp [builder.HARDWARE_MOST] at this
    omega
  refine ⟨by omega, ?_⟩
  cases id : s.client_id with
  | Absent | Hardware =>
    simp only [id] at run ⊢
    split at run
    · simp at run
    next some_ => exact fun none_ => some_ (UScalar.eq_of_val_eq (len.trans none_))
  | Octets x =>
    simp only [id] at run ⊢
    split at run
    · simp at run
    next long =>
    have : ¬ x.val.length < builder.CLIENT_ID_LEAST.val := long
    simp [builder.CLIENT_ID_LEAST] at this
    omega

theorem request_list_sound_eq (x : Slice U8) :
    builder.request_list_sound x =
      ok (x.val.any keptBeforeDiscover && !x.val.any framingCode) := by
  unfold builder.request_list_sound
  rw [DhcpClientEncode.request_list_sound_loop_spec x _ false false 0#usize rfl (Nat.zero_le _)]
  simp

theorem requests_ok {s : setup.Settings} (run : builder.requests s = ok (.Ok ())) :
    (∀ x, s.request_list = some x →
      (x.val.any keptBeforeDiscover && !x.val.any framingCode) = true) ∧
      (∀ x, s.vendor_class = some x → x.len ≠ 0#usize) ∧
      (∀ a, s.known_server = some a → Dhcp.hostAddress (UInt32.ofNat (num a).val) = true) ∧
      ¬ s.message_bytes < builder.MESSAGE_LEAST := by
  unfold builder.requests at run
  simp only [request_list_sound_eq, DhcpAddress.to_bits_eq, host_address_spec, bind_ok] at run
  repeat' split at run
  all_goals simp_all

theorem option_octets_ok {n m : Usize} (run : builder.option_octets n = ok m) :
    m.val = octs n.val := by
  obtain ⟨r, call, value⟩ := DhcpClientEncode.option_octets_spec n
  exact ok_inj (call.symm.trans run) ▸ value

theorem list_octets_ok {x : Option (Slice U8)} {n : Usize} (run : builder.list_octets x = ok n) :
    n.val = listOcts x := by
  cases x with
  | none => exact congrArg UScalar.val (ok_inj run).symm
  | some x => exact option_octets_ok run

theorem sends_fit_ok {s : setup.Settings} (run : builder.sends_fit s = ok (.Ok ())) :
    244 + clientIdOcts s +
      max (16 + (if s.requested_lease.isSome then 6 else 0) + listOcts s.request_list +
        listOcts s.vendor_class) 28 ≤ 548 := by
  unfold builder.sends_fit at run
  obtain ⟨n, size, len⟩ := hardware_length_ok s.hardware
  rw [size, bind_ok] at run
  obtain ⟨id, id_, run⟩ := bind_eq_ok.mp run
  obtain ⟨lease, lease_, run⟩ := bind_eq_ok.mp run
  obtain ⟨list, list_, run⟩ := bind_eq_ok.mp run
  obtain ⟨«class», class_, run⟩ := bind_eq_ok.mp run
  obtain ⟨lists, lists_, run⟩ := bind_eq_ok.mp run
  obtain ⟨a, a_, run⟩ := bind_eq_ok.mp run
  obtain ⟨select, select_, run⟩ := bind_eq_ok.mp run
  have id_ : id.val = clientIdOcts s := by
    unfold builder.id_octets at id_
    unfold clientIdOcts
    cases kind : s.client_id with
    | Absent => simp only [kind] at id_ ⊢; rw [← ok_inj id_]; rfl
    | Hardware =>
      simp only [kind] at id_ ⊢
      obtain ⟨all, sum, id_⟩ := bind_eq_ok.mp id_
      have sum : all.val = 1 + n.val := add_val sum
      rw [option_octets_ok id_, sum, len]
    | Octets x => simp only [kind] at id_ ⊢; exact option_octets_ok id_
  have lease_ : lease.val = if s.requested_lease.isSome then 6 else 0 := by
    unfold builder.lease_octets at lease_
    cases kind : s.requested_lease <;> simp only [kind] at lease_ ⊢ <;> rw [← ok_inj lease_] <;> rfl
  rw [← id_, ← lease_, ← list_octets_ok list_, ← list_octets_ok class_]
  have := add_val lists_
  have : a.val = 16 + lease.val := add_val a_
  have := add_val select_
  have most {bytes : Usize} (fits : ¬ bytes > MAX_SEND) : bytes.val ≤ 548 := by
    have : ¬ MAX_SEND.val < bytes.val := fits
    rw [DhcpClientEncode.max_send_val] at this
    omega
  have start {b c d e : Usize} (b_ : dhcp.MIN_MESSAGE + 4#usize = ok b) (c_ : b + id = ok c)
      (d_ : c + d = ok e) : e.val = 244 + id.val + d.val := by
    have : b.val = dhcp.MIN_MESSAGE.val + 4 := add_val b_
    simp [dhcp.MIN_MESSAGE] at this
    have := add_val c_
    have := add_val d_
    omega
  split at run
  all_goals
    next more =>
    obtain ⟨b, b_, run⟩ := bind_eq_ok.mp run
    obtain ⟨c, c_, run⟩ := bind_eq_ok.mp run
    obtain ⟨d, d_, run⟩ := bind_eq_ok.mp run
    split at run
    · simp at run
    next fits =>
    have := most fits
    have sum := start b_ c_ d_
    simp at more sum
    omega

theorem whole_seconds_ok {t : setup.TimeSpan} {n : U32} (run : t.whole_seconds = ok (some n)) :
    n.val = t.seconds.val + if t.nanoseconds.val = 0 then 0 else 1 := by
  unfold setup.TimeSpan.whole_seconds at run
  simp only [lift, bind_ok] at run
  split at run
  · simp at run
  obtain ⟨all, sum, run⟩ := bind_eq_ok.mp run
  split at run
  · simp at run
  next few =>
  simp at run few
  have value : n.val = all.val := by
    rw [← run, UScalar.cast_val_eq]
    exact Nat.mod_eq_of_lt (by simp [U32.rMax] at few ⊢; omega)
  rw [value]
  by_cases whole : t.nanoseconds = 0#u32
  · rw [ite_eq_left whole] at sum
    simp [whole, ok_inj sum]
  · rw [ite_eq_right whole] at sum
    have := UScalar.add_equiv t.seconds 1#u64
    rw [sum] at this
    have part : t.nanoseconds.val ≠ 0 := fun none_ => whole (UScalar.eq_of_val_eq none_)
    simpa [part] using this.2.1

/-- What a message says of a lease of the span `t`: its seconds, as `Says` has them. -/
def Lasts : Option setup.TimeSpan → Duration → Prop
  | some t, .Seconds n =>
    n.val = t.seconds.val + (if t.nanoseconds.val = 0 then 0 else 1) ∧ n.val < 4294967295
  | none, .Infinity => True
  | _, _ => False

theorem span_carried_ok {t : setup.TimeSpan} {d : Duration} (run : t.carried = ok (.Ok d)) :
    Lasts (some t) d := by
  simp only [setup.TimeSpan.carried, lift, bind_ok] at run
  split at run
  · next few =>
    obtain rfl := core.result.Result.Ok.inj (ok_inj run)
    have most : (UScalar.cast .U64 core.num.U32.MAX).val = 4294967295 := rfl
    have top := U64.max_eq
    rw [UScalar.lt_equiv, most] at few
    simp only [Lasts, UScalar.cast_val_eq, core.num.U64.saturating_add_val_eq,
      UScalar.cast_fromBool_val_eq, UScalarTy.numBits] at few ⊢
    by_cases whole : t.nanoseconds.val = 0 <;> simp [whole, Nat.pos_iff_ne_zero] at few ⊢ <;> omega
  · simp at run

theorem carried_ok {l : LeaseTime} {d : Duration}
    (run : setup.LeaseTime.carried l = ok (.Ok d)) : Says l d := by
  cases l with
  | NoEnd =>
    rw [carried_no_end] at run
    obtain rfl := core.result.Result.Ok.inj (ok_inj run)
    trivial
  | Ends time =>
    rw [carried_ends] at run
    cases d with
    | Seconds n => exact span_carried_ok run
    | Infinity => exact (span_carried_ok run).elim

/-- `waits` are the spans of the settings `s`, in the units the client counts in. -/
structure WaitsOf (s : setup.Settings) (waits : setup.Waits) : Prop where
  collect : s.collect_offers.milliseconds = ok (some waits.collect_ms)
  nak_backoff : s.nak_backoff_most.milliseconds = ok (some waits.nak_backoff_ms)
  bound_lease_least : s.bound_lease_least.whole_seconds = ok (some waits.lease_s)
  requested_lease : Option.Rel Says s.requested_lease waits.requested_lease

theorem waits_ok {s : setup.Settings} {waits : setup.Waits}
    (run : builder.waits s = ok (.Ok waits)) : WaitsOf s waits := by
  unfold builder.waits at run
  obtain ⟨o, collect, run⟩ := bind_eq_ok.mp run
  cases o with
  | none =>
    obtain ⟨a, -, run⟩ := bind_eq_ok.mp run
    obtain ⟨b, -, run⟩ := bind_eq_ok.mp run
    simp at run
  | some collect_ms =>
    obtain ⟨o, nak_backoff, run⟩ := bind_eq_ok.mp run
    cases o with
    | none =>
      obtain ⟨a, -, run⟩ := bind_eq_ok.mp run
      obtain ⟨b, -, run⟩ := bind_eq_ok.mp run
      simp at run
    | some nak_ms =>
      obtain ⟨o, least, run⟩ := bind_eq_ok.mp run
      cases o with
      | none => simp at run
      | some lease_s =>
        have last {asked : Option fictionet_engine_dhcp.Duration}
            (same : Option.Rel Says s.requested_lease asked)
            (run : (do
              let r ← setup.LeaseTime.carried s.lease_least
              match r with
              | core.result.Result.Ok lease =>
                ok (core.result.Result.Ok ⟨asked, lease, collect_ms, nak_ms, lease_s⟩)
              | core.result.Result.Err seconds => do
                let most ← builder.LEASE_MOST_S
                ok (core.result.Result.Err (builder.BuildError.LeaseLeast seconds most))) =
                  ok (core.result.Result.Ok waits)) : WaitsOf s waits := by
          obtain ⟨r, -, run⟩ := bind_eq_ok.mp run
          cases r with
          | Ok lease =>
            obtain rfl := core.result.Result.Ok.inj (ok_inj run)
            exact ⟨collect, nak_backoff, least, same⟩
          | Err e =>
            obtain ⟨_, -, run⟩ := bind_eq_ok.mp run
            cases ok_inj run
        cases asked : s.requested_lease with
        | none => rw [asked] at run last; exact last .none run
        | some lease =>
          rw [asked] at run last
          obtain ⟨r, told, run⟩ := bind_eq_ok.mp run
          cases r with
          | Ok lease => exact last (.some (carried_ok told)) run
          | Err e =>
            obtain ⟨_, -, run⟩ := bind_eq_ok.mp run
            cases ok_inj run

/-- A call with `?` that let the program go on: `next` is all after it. -/
theorem try_ok {T U E : Type} {r : Result (core.result.Result T E)}
    {next : core.ops.control_flow.ControlFlow (core.result.Result Never E) T →
      Result (core.result.Result U E)} {u : U}
    (run : (do
      let x ← r
      let flow ← core.result.Result.Insts.CoreOpsTry.branch x
      next flow) = ok (.Ok u))
    (stop : ∀ e, next (.Break (.Err e)) ≠ ok (.Ok u) := by
      intro e; simp [Library.result_residual_same]) :
    ∃ v, r = ok (.Ok v) ∧ next (.Continue v) = ok (.Ok u) := by
  obtain ⟨x, call, run⟩ := bind_eq_ok.mp run
  cases x with
  | Ok v =>
    rw [Library.result_branch_ok, bind_ok] at run
    exact ⟨v, call, run⟩
  | Err e =>
    rw [Library.result_branch_err, bind_ok] at run
    exact absurd run (stop e)

/-- `builder.Builder.checked`. -/
theorem checked_ok {A : Type} {b : builder.Builder A} {waits : setup.Waits}
    (run : builder.Builder.checked b = ok (.Ok waits)) : Checked b.settings waits := by
  unfold builder.Builder.checked at run
  split at run
  · simp at run
  split at run
  · simp at run
  obtain ⟨_, identity, run⟩ := try_ok run
  obtain ⟨_, requests, run⟩ := try_ok run
  obtain ⟨_, -, run⟩ := try_ok run
  obtain ⟨_, fit, run⟩ := try_ok run
  obtain ⟨hardware, client_id⟩ := identity_ok identity
  obtain ⟨request_list, vendor_class, known_server, message_bytes⟩ := requests_ok requests
  exact {
    hardware, client_id, known_server
    request_list := fun x set => by
      have sound := request_list x set
      simp [framingCode] at sound
      refine ⟨fun c inside => ?_, ?_⟩
      · simpa using sound.2 c inside
      · simpa [List.filter_eq_nil_iff] using sound.1
    vendor_class := fun x set none_ => vendor_class x set (UScalar.eq_of_val_eq none_)
    message_bytes := by
      have : ¬ b.settings.message_bytes.val < builder.MESSAGE_LEAST.val := message_bytes
      simpa [builder.MESSAGE_LEAST] using this
    fits := sends_fit_ok fit
    requested_lease := (waits_ok run).requested_lease
    bound_lease_least := whole_seconds_ok (waits_ok run).bound_lease_least }

theorem HeldMaybe.octs {vals : List U8} {x : Option (Slice U8)}
    {span : Option server.config.Span} (held : HeldMaybe vals x span) :
    DhcpClientEncode.spanOcts span = listOcts x := by
  cases x with
  | none => simp only [HeldMaybe] at held; rw [held]; rfl
  | some x =>
    simp only [HeldMaybe] at held
    obtain ⟨_, rfl, held⟩ := held
    exact congrArg DhcpClientEncode.octs held.length

/-- A checked configuration's messages fit and encode. -/
theorem Copied.accepted {s : setup.Settings} {waits : setup.Waits} {cfg : ClientConfig}
    {vals : List U8} (copied : Copied s waits cfg vals) (checked : Checked s waits) :
    Accepted cfg vals where
  hlen := by rw [copied.hlen]; exact checked.hardware
  id_octets := fun span is => by
    have held := copied.client_id
    have least := checked.client_id
    cases id : s.client_id with
    | Absent | Hardware => simp only [id, HeldId] at held; rw [held] at is; cases is
    | Octets x =>
      simp only [id, HeldId] at held least
      obtain ⟨_, same, held⟩ := held
      obtain rfl := Identifier.Octets.inj (same.symm.trans is)
      have := held.length
      exact ⟨by omega, held.inside (List.ne_nil_of_length_pos (by omega))⟩
  id_hardware := fun is => by
    have held := copied.client_id
    have some_ := checked.client_id
    rw [copied.hlen]
    cases id : s.client_id with
    | Absent | Hardware => simpa only [id] using some_
    | Octets x =>
      simp only [id, HeldId] at held
      obtain ⟨_, same, -⟩ := held
      rw [same] at is
      cases is
  prl := fun span is => by
    have held := copied.request_list
    cases list : s.request_list with
    | none => simp only [list, HeldMaybe] at held; rw [held] at is; cases is
    | some x =>
      simp only [list, HeldMaybe] at held
      obtain ⟨_, same, held⟩ := held
      obtain rfl := Option.some.inj (same.symm.trans is)
      obtain ⟨codes, kept⟩ := checked.request_list x list
      rw [held.octets]
      exact ⟨held.inside fun none_ => kept (by simp [none_]), codes, kept⟩
  vendor := fun span is => by
    have held := copied.vendor_class
    cases list : s.vendor_class with
    | none => simp only [list, HeldMaybe] at held; rw [held] at is; cases is
    | some x =>
      simp only [list, HeldMaybe] at held
      obtain ⟨_, same, held⟩ := held
      obtain rfl := Option.some.inj (same.symm.trans is)
      have some_ := checked.vendor_class x list
      exact ⟨held.inside (List.ne_nil_of_length_pos (by omega)), held.length ▸ some_⟩
  maximum_size := by rw [copied.message_bytes]; exact checked.message_bytes
  fits := by
    have fits := checked.fits
    have id : DhcpClientEncode.idOcts cfg = clientIdOcts s := by
      have held := copied.client_id
      unfold DhcpClientEncode.idOcts clientIdOcts
      cases id : s.client_id with
      | Absent | Hardware => simp only [id, HeldId] at held ⊢; simp only [held, copied.hardware]
      | Octets x =>
        simp only [id, HeldId] at held ⊢
        obtain ⟨_, same, held⟩ := held
        simp only [same, held.length]
    have lease : DhcpClientEncode.leaseOcts cfg = if s.requested_lease.isSome then 6 else 0 := by
      unfold DhcpClientEncode.leaseOcts
      have told := checked.requested_lease
      rw [copied.requested_lease]
      generalize s.requested_lease = lease, waits.requested_lease = asked at told ⊢
      cases told <;> rfl
    rw [id, lease, copied.request_list.octs, copied.vendor_class.octs]
    exact fits

end DhcpEffect
