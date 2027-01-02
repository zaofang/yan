//! File types for source discovery. Walk only real directories and include only files and links to
//! files.

use std::fs::FileType;
use std::io;
use std::path::Path;

pub fn kind(path: &Path) -> io::Result<FileType> {
    std::fs::symlink_metadata(path).map(|meta| meta.file_type())
}

/// Whether `path`, of the kind `ty`, is listed as a file: it is one, or a link that leads to one or
/// nowhere. A link that cannot be followed stays listed so that what needs the file is told why it
/// has no text, in place of finding no such module (#4679).
pub fn is_file(path: &Path, ty: FileType) -> bool {
    ty.is_file() || ty.is_symlink() && std::fs::metadata(path).map_or(true, |m| m.is_file())
}
