use fictionet_difftest::router::allowed::why;

/// An IPv4 packet of `length` octets in a frame, with `place` for its flags
/// and offset.
fn frame(from: [u8; 4], id: u8, place: u16, length: u16) -> Vec<u8> {
    let mut frame = vec![2; 12];
    frame.extend([8, 0, 0x45, 0]);
    frame.extend(length.to_be_bytes());
    frame.extend([0, id]);
    frame.extend(place.to_be_bytes());
    frame.extend([64, 17, 0, 0]);
    frame.extend(from);
    frame.extend([10, 1, 0, 9]);
    frame.resize(14 + usize::from(length), 0);
    frame
}

const HOST: [u8; 4] = [10, 0, 0, 9];

#[test]
fn a_dropped_fragment_is_allowed_only_when_a_part_has_no_offset() {
    // The second link takes 1,280 octets: 157 blocks in the first part.
    let given = frame(HOST, 1, 0x2000 + 8035, 1420);
    let parts = [
        (1, frame(HOST, 1, 0x2000 + 8035, 1276)),
        (1, frame(HOST, 1, 0x2000, 164)),
    ];
    assert!(why(&given, &parts, &[]).is_some());

    let given = frame(HOST, 1, 0x2000 + 8034, 1420);
    let parts = [
        (1, frame(HOST, 1, 0x2000 + 8034, 1276)),
        (1, frame(HOST, 1, 0x2000 + 8191, 164)),
    ];
    assert_eq!(why(&given, &parts, &[]), None);
}

#[test]
fn a_plain_silent_drop_is_reported() {
    let given = frame(HOST, 1, 100, 1420);
    // Linux sends something of its own, whose offset is zero.
    let own = [(1, frame([10, 1, 0, 2], 7, 0, 100))];
    assert_eq!(why(&given, &own, &[]), None);
    let parts = [
        (1, frame(HOST, 1, 0x2000 + 100, 1276)),
        (1, frame(HOST, 1, 257, 164)),
    ];
    assert_eq!(why(&given, &parts, &[]), None);
}
