#![cfg(feature = "alloc")]
#![forbid(unsafe_code)]

use nom::{error::Error, IResult, Parser};

#[test]
fn complete_str_stops_on_empty_normal_before_and_after_prefix() {
  for (input, remainder, output) in [
    (";", ";", ""),
    ("ab;", ";", "ab"),
    ("", "", ""),
    ("ab", "", "ab"),
  ] {
    let result: IResult<&str, String> = nom::bytes::complete::escaped_transform(
      nom::character::complete::alpha0,
      '\\',
      nom::combinator::value("\n", nom::bytes::complete::tag("n")),
    )
    .parse(input);
    assert_eq!(result, Ok((remainder, String::from(output))));
  }
}

#[test]
fn streaming_str_stops_on_empty_normal_before_and_after_prefix() {
  for (input, remainder, output) in [(";", ";", ""), ("ab;", ";", "ab")] {
    let result: IResult<&str, String> = nom::bytes::streaming::escaped_transform(
      nom::character::streaming::alpha0,
      '\\',
      nom::combinator::value("\n", nom::bytes::streaming::tag("n")),
    )
    .parse(input);
    assert_eq!(result, Ok((remainder, String::from(output))));
  }
  for input in ["", "ab"] {
    let result: IResult<&str, String> = nom::bytes::streaming::escaped_transform(
      nom::character::streaming::alpha0,
      '\\',
      nom::combinator::value("\n", nom::bytes::streaming::tag("n")),
    )
    .parse(input);
    assert!(matches!(result, Err(nom::Err::Incomplete(_))));
  }
}

#[test]
fn complete_bytes_stops_on_empty_normal_before_and_after_prefix() {
  for (input, remainder, output) in [
    (&b";"[..], &b";"[..], &b""[..]),
    (&b"ab;"[..], &b";"[..], &b"ab"[..]),
    (&b""[..], &b""[..], &b""[..]),
    (&b"ab"[..], &b""[..], &b"ab"[..]),
  ] {
    let result: IResult<&[u8], Vec<u8>> = nom::bytes::complete::escaped_transform(
      nom::character::complete::alpha0,
      '\\',
      nom::combinator::value(&b"\n"[..], nom::bytes::complete::tag(&b"n"[..])),
    )
    .parse(input);
    assert_eq!(result, Ok((remainder, output.to_vec())));
  }
}

#[test]
fn streaming_bytes_stops_on_empty_normal_before_and_after_prefix() {
  for (input, remainder, output) in [
    (&b";"[..], &b";"[..], &b""[..]),
    (&b"ab;"[..], &b";"[..], &b"ab"[..]),
  ] {
    let result: IResult<&[u8], Vec<u8>> = nom::bytes::streaming::escaped_transform(
      nom::character::streaming::alpha0,
      '\\',
      nom::combinator::value(&b"\n"[..], nom::bytes::streaming::tag(&b"n"[..])),
    )
    .parse(input);
    assert_eq!(result, Ok((remainder, output.to_vec())));
  }
  for input in [&b""[..], &b"ab"[..]] {
    let result: IResult<&[u8], Vec<u8>> = nom::bytes::streaming::escaped_transform(
      nom::character::streaming::alpha0,
      '\\',
      nom::combinator::value(&b"\n"[..], nom::bytes::streaming::tag(&b"n"[..])),
    )
    .parse(input);
    assert!(matches!(result, Err(nom::Err::Incomplete(_))));
  }
}

#[test]
fn ordinary_nonempty_normal_and_escape_modes_are_preserved() {
  let complete: IResult<&str, String> = nom::bytes::complete::escaped_transform(
    nom::character::complete::alpha1,
    '\\',
    nom::combinator::value("\n", nom::bytes::complete::tag("n")),
  )
  .parse("A\\nB;");
  let streaming: IResult<&str, String> = nom::bytes::streaming::escaped_transform(
    nom::character::streaming::alpha1,
    '\\',
    nom::combinator::value("\n", nom::bytes::streaming::tag("n")),
  )
  .parse("A\\nB;");
  assert_eq!(complete, Ok((";", String::from("A\nB"))));
  assert_eq!(streaming, complete);
  let complete: IResult<&[u8], Vec<u8>> = nom::bytes::complete::escaped_transform(
    nom::character::complete::alpha1,
    '\\',
    nom::combinator::value(&b"\n"[..], nom::bytes::complete::tag(&b"n"[..])),
  )
  .parse(&b"A\\nB;"[..]);
  let streaming: IResult<&[u8], Vec<u8>> = nom::bytes::streaming::escaped_transform(
    nom::character::streaming::alpha1,
    '\\',
    nom::combinator::value(&b"\n"[..], nom::bytes::streaming::tag(&b"n"[..])),
  )
  .parse(&b"A\\nB;"[..]);
  assert_eq!(complete, Ok((&b";"[..], b"A\nB".to_vec())));
  assert_eq!(streaming, complete);
}

#[test]
fn output_check_mode_recognizes_only_consumed_prefix() {
  let parser = nom::bytes::escaped_transform::<_, Error<&str>, _, _, _, String>(
    nom::character::complete::alpha0,
    '\\',
    nom::combinator::value("\n", nom::bytes::complete::tag("n")),
  );
  let result: IResult<&str, &str> = nom::combinator::recognize(parser).parse_complete("ab;");
  assert_eq!(result, Ok((";", "ab")));
}
